/-!
# IdeologyAudit · 意识形态论证结构审计骨架

定位：不裁决价值对错，只把前提、公理、推理、边界显式化。
五层分类：定义 / 经验断言 / 价值公理 / 定理 / 修辞（`ClaimKind`）。
共享推理核（`Excludes`）是参数，不是公理：每个理论在自己的上下文里，
冲突因此落在「价值公理 + 共享桥」的选择上，而不落在推理层。

钉死命题：
1. 只有 `.theorem` 类主张承担证明义务；`.rhetoric` 一律不进证明。
2. 两条价值公理 + 一条共享桥不可能同时成立（`no_joint_theory`）。
3. 共享桥可反向读（`excludes_swap`）。
4. 单边自洽：只取 E、不取 F 时桥与公理相容（`theoryA_consistent`）。
5. 无桥时两条价值公理可共存（`axioms_coexist_without_bridge`）——
   冲突不在公理本身，在公理 + 桥的组合。
6. 五类标签恰五条（`kinds_length`）。

纯 core Lean 4.36，零 sorry，无 axiom，公理面在 {propext} 内。
-/

-- 1. 命题类型标签：防止把口号当定理
inductive ClaimKind where
  | definition     -- 定义
  | empirical      -- 经验断言（需史料／统计）
  | valueAxiom     -- 价值公理（不可由 Lean 裁决）
  | theorem        -- 由公理与规则推出
  | rhetoric       -- 修辞／号召，不进证明
deriving Repr, DecidableEq

/-- 五类标签。 -/
def kinds : List ClaimKind :=
  [.definition, .empirical, .valueAxiom, .theorem, .rhetoric]

theorem kinds_length : kinds.length = 5 := rfl

structure Claim where
  kind : ClaimKind
  name : String
  prop : Prop

/-- 只有 `.theorem` 类的主张承担证明义务。 -/
def ClaimKind.proofBearing : ClaimKind → Bool
  | .theorem => true
  | _ => false

def Claim.proofBearing (c : Claim) : Bool := c.kind.proofBearing

theorem only_theorem_bears_proof (k : ClaimKind) :
    k.proofBearing = true ↔ k = .theorem := by
  cases k <;> decide

theorem rhetoric_not_proof (c : Claim) (h : c.kind = .rhetoric) :
    c.proofBearing = false := by
  simp only [Claim.proofBearing, h, ClaimKind.proofBearing]

-- 2. 共享推理核：双方都承认的规则模板（参数，不是公理）
/-- 强形式互斥桥：E 成立则 F 不成立。 -/
def Excludes (E F : Prop) : Prop := E → ¬ F

theorem excludes_swap (E F : Prop) (bridge : Excludes E F) : Excludes F E :=
  fun hF hE => bridge hE hF

-- 3. 冲突定位：两条价值公理 + 共享桥不可能同时成立
theorem no_joint_theory (E F : Prop) (bridge : Excludes E F) : ¬ (E ∧ F) :=
  fun h => bridge h.1 h.2

theorem conflict_at_axiom_layer (E F : Prop)
    (hE : E) (hF : F) (bridge : Excludes E F) : False :=
  bridge hE hF

-- 4. 单边自洽：只取 E、不取 F 时，桥与公理相容
theorem theoryA_consistent :
    ∃ E F : Prop, E ∧ ¬ F ∧ Excludes E F :=
  ⟨True, False, trivial, id, fun _ => id⟩

-- 5. 无桥时两条价值公理可共存：冲突不在公理本身，在公理 + 桥的组合
theorem axioms_coexist_without_bridge :
    ∃ E F : Prop, E ∧ F :=
  ⟨True, True, trivial, trivial⟩

-- 6. 审计记录：冲突不在推理层，在公理层
/-- 未证边界（机器可查）：价值公理不被共享推理核强制——
存在核心成立而公理失败的模型（E 取假、F 取真即可）。 -/
def unprovedBoundaryProp : Prop :=
  ∃ (E F : Prop), Excludes E F ∧ ¬ E

theorem unprovedBoundary_holds : unprovedBoundaryProp :=
  ⟨False, True, fun h => h.elim, id⟩

structure Audit where
  theory : String
  valueAxioms : List String
  empiricalAssumptions : List String
  derivedClaims : List String
  /-- 未证边界：本理论假定但不证明的命题（Prop 字段，机器可查）。 -/
  unprovedBoundary : Prop
  claims : List Claim

def auditA : Audit := {
  theory := "EfficiencyFirst",
  valueAxioms := ["EfficiencyFirst（价值公理）"],
  empiricalAssumptions := [],
  derivedClaims := ["¬ FairnessFirst（由 E 与互斥桥推出）"],
  unprovedBoundary := unprovedBoundaryProp,
  claims := [
    { kind := .valueAxiom, name := "效率优先", prop := True },
    { kind := .theorem, name := "A_conclusion", prop := True },
    { kind := .rhetoric, name := "口号", prop := True }
  ]
}

def auditB : Audit := {
  theory := "FairnessFirst",
  valueAxioms := ["FairnessFirst（价值公理）"],
  empiricalAssumptions := [],
  derivedClaims := ["¬ EfficiencyFirst（由 F 与互斥桥推出）"],
  unprovedBoundary := unprovedBoundaryProp,
  claims := [
    { kind := .valueAxiom, name := "公平优先", prop := True },
    { kind := .theorem, name := "B_conclusion", prop := True },
    { kind := .rhetoric, name := "口号", prop := True }
  ]
}

-- 7. 边界可查：两条审计记录的边界命题都可证
theorem auditA_boundary : auditA.unprovedBoundary := unprovedBoundary_holds

theorem auditB_boundary : auditB.unprovedBoundary := unprovedBoundary_holds
