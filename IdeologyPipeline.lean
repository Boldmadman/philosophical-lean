import IdeologyAudit
import IdeologyParse
import IdeologyCompare
import IdeologyFidelity

/-!
# IdeologyAudit · 一条链：文本 → 五层拆解 → 多理论对比 → 保真假设

把前三个模块串成一条流水线，并把「哪些是定理、哪些是假设」摆成台账。

四站：
1. 拆解：`decompose : List String → List Parsed`（`IdeologyParse`）。
2. 证明义务：只留标成定理的句子（`proofObligations`），
   证：清单里的每条都属定理类，且清单是原列表的子集、不更长。
3. 对比：共享桥下两条价值公理不可同取（`IdeologyCompare`）。
4. 保真：推论跨语言保持，前提是 `Faithful`（`IdeologyFidelity`）——这一步是条件句。

台账 `ledger` 把各站标成三类：已证 / 条件句 / 假设。
并证两件反面的事：
- 整条链的结论（`pipeline_summary`）是三件事实的合取，每件各归其位；
- 抽掉保真假设，推论保持就不成立（`chain_breaks_without_faithful`）。

纯 core Lean 4.36，零 sorry，无 axiom。
-/

namespace IdeologyPipeline
open IdeologyParse IdeologyCompare IdeologyFidelity

-- 1. 证明义务清单：只留定理类句子

/-- 从拆解结果里挑出承担证明义务的句子。 -/
def proofObligations (ps : List Parsed) : List Parsed :=
  ps.filter Parsed.proofBearing

/-- 清单里的句子，恰是「在拆解结果里且标签为定理」的那些。 -/
theorem mem_proofObligations_iff (ps : List Parsed) (p : Parsed) :
    p ∈ proofObligations ps ↔ p ∈ ps ∧ p.kind = some .theorem := by
  unfold proofObligations
  rw [List.mem_filter]
  constructor
  · intro h
    exact ⟨h.1, (parsed_proofBearing_iff p).mp h.2⟩
  · intro h
    exact ⟨h.1, (parsed_proofBearing_iff p).mpr h.2⟩

/-- 清单是拆解结果的子集。 -/
theorem proofObligations_subset (ps : List Parsed) :
    ∀ p ∈ proofObligations ps, p ∈ ps := by
  intro p hp
  exact ((mem_proofObligations_iff ps p).mp hp).1

/-- 清单里的每条都属定理类。 -/
theorem proofObligations_all_theorem (ps : List Parsed) :
    ∀ p ∈ proofObligations ps, p.kind = some .theorem := by
  intro p hp
  exact ((mem_proofObligations_iff ps p).mp hp).2

/-- 清单不会比拆解结果更长。 -/
theorem proofObligations_length_le (ps : List Parsed) :
    (proofObligations ps).length ≤ ps.length :=
  List.length_filter_le Parsed.proofBearing ps

-- 2. 整条链的产物

/-- 流水线产物：原文、拆解结果、证明义务清单。 -/
structure Report where
  text : List String
  parsed : List Parsed
  obligations : List Parsed

/-- 对一段文本跑完整条链的前两站。 -/
def report (text : List String) : Report :=
  { text := text
    parsed := decompose text
    obligations := proofObligations (decompose text) }

/-- 产物里的清单确实来自它的拆解结果。 -/
theorem report_obligations_subset (text : List String) :
    ∀ p ∈ (report text).obligations, p ∈ (report text).parsed :=
  proofObligations_subset (decompose text)

/-- 产物里的清单只含定理类句子。 -/
theorem report_obligations_all_theorem (text : List String) :
    ∀ p ∈ (report text).obligations, p.kind = some .theorem :=
  proofObligations_all_theorem (decompose text)

/-- 产物保长：拆解结果与原句数相同。 -/
theorem report_parsed_length (text : List String) :
    (report text).parsed.length = text.length :=
  decompose_length text

-- 3. 四站合一的条件句

/-- 整条链的总结：拆解只放行定理类；对比在共享桥下排除同取；推论跨语言靠保真。 -/
theorem pipeline_summary (text : List String) (E F : Prop) (bridge : Excludes E F)
    {W : Type} {S T : Language W} {τ : S.Stmt → T.Stmt} (hF : Faithful S T τ)
    {Γ : List S.Stmt} {φ : S.Stmt} (hE : Entails S Γ φ) :
    (∀ p ∈ (report text).obligations, p.kind = some .theorem) ∧
    ¬ (E ∧ F) ∧
    Entails T (Γ.map τ) (τ φ) :=
  ⟨report_obligations_all_theorem text,
   no_joint_theory E F bridge,
   faithful_preserves_entails hF hE⟩

/-- 抽掉保真假设，推论保持不成立：源里空前提推出真句，翻成恒假后就不成立。 -/
theorem chain_breaks_without_faithful :
    ∃ (τ : Bool → Bool) (Γ : List Bool) (φ : Bool),
      Entails (boolLang Unit) Γ φ ∧
      ¬ Entails (boolLang Unit) (Γ.map τ) (τ φ) := by
  refine ⟨fun _ => false, [], true, ?_, ?_⟩
  · intro _ _
    rfl
  · intro h
    have hf : (false : Bool) = true :=
      h () (fun ψ hψ => (List.not_mem_nil hψ).elim)
    exact Bool.false_ne_true hf

-- 4. 台账：哪些是定理、哪些是假设

/-- 一站的证据状态。 -/
inductive Status where
  | proved      -- 内核已证
  | conditional -- 已证条件句，前提待假设
  | assumed     -- 只能作假设，内核不管
deriving Repr, DecidableEq

structure Station where
  name : String
  status : Status
  note : String

/-- 四站的台账。 -/
def ledger : List Station :=
  [ { name := "五层拆解规则", status := .proved, note := "IdeologyParse：优先级、穷尽性、保序保长" }
  , { name := "证明义务清单", status := .proved, note := "proofObligations 恰为定理类句子" }
  , { name := "多理论冲突", status := .proved, note := "共享桥下两条价值公理不可同取" }
  , { name := "推论跨语言保持", status := .conditional, note := "前提是翻译保真 Faithful" }
  , { name := "翻译保真", status := .assumed, note := "内核证不了，须外部语义对照" }
  , { name := "分类在语义上正确", status := .assumed, note := "句法规则只证规则性质" }
  , { name := "价值公理本身", status := .assumed, note := "不裁决对错" }
  ]

/-- 台账里既有已证的站，也有只能作假设的站。 -/
theorem ledger_has_proved_and_assumed :
    ledger.any (fun s => s.status == .proved) = true ∧
    ledger.any (fun s => s.status == .assumed) = true := by
  decide

/-- 台账计数：已证 3 站、条件句 1 站、假设 3 站。 -/
theorem ledger_counts :
    ledger.countP (fun s => s.status == .proved) = 3 ∧
    ledger.countP (fun s => s.status == .conditional) = 1 ∧
    ledger.countP (fun s => s.status == .assumed) = 3 := by
  decide

/-- 台账里标成假设的站，不承担证明义务（与五层分类的「修辞不进证明」同调）。 -/
theorem assumed_stations_are_not_proved :
    ∀ s ∈ ledger, s.status = .assumed → s.status ≠ .proved := by
  intro s _ h
  rw [h]
  intro hc
  exact Status.noConfusion hc

end IdeologyPipeline
