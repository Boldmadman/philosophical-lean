import IdeologyAudit

/-!
# IdeologyAudit · 解析规则：自然语言论证 → 五层拆解

把一段文字论证拆成句子，按优先级把每句归到五层之一（或「未识别」）：

  定义 > 修辞 > 价值公理 > 经验断言 > 定理 > 未识别

优先级理由：
1. 定义是约定（「定义为／是指／记作」），先摘。
2. 修辞是表层口号（「口号／号召／坚信／！」），先摘出去，防止它混进证明层。
3. 价值公理（「应当／必须／值得／优先／公平」）——不可由 Lean 裁决，只作假设。
4. 经验断言（「数据／统计／史料／实验／调查／观测」）——待外部证据。
5. 定理（「因此／所以／推出／由此」）——承担证明义务。
6. 都没命中：标「未识别」（`none`），交人工，不自动入账。

只证规则的性质（可判定、优先级、只落在五类里、修辞不进证明、拆解保序保长），
不证「分类在语义上正确」——那是审计者的活。
纯 core Lean 4.36，零 sorry，无 axiom。
-/

namespace IdeologyParse

/-- 线索命中：句子 `s` 含词表 `ws` 中任一词。 -/
def hit (s : String) (ws : List String) : Bool :=
  ws.any (fun w => (s.splitOn w).length > 1)

def cueDef  : List String := ["定义为", "是指", "即指", "记作"]
def cueRhet : List String := ["口号", "号召", "坚信", "！"]
def cueVal  : List String := ["应当", "必须", "值得", "优先", "公平"]
def cueEmp  : List String := ["数据", "统计", "史料", "实验", "调查", "观测"]
def cueThm  : List String := ["因此", "所以", "推出", "由此"]

/-- 单句五层拆解（按优先级链）。 -/
def classify (s : String) : Option ClaimKind :=
  if hit s cueDef then some .definition
  else if hit s cueRhet then some .rhetoric
  else if hit s cueVal then some .valueAxiom
  else if hit s cueEmp then some .empirical
  else if hit s cueThm then some .theorem
  else none

-- 1. 优先级定理：前级不命中，后级才生效
theorem classify_def (s : String) (h : hit s cueDef = true) :
    classify s = some .definition := by
  simp [classify, h]

theorem classify_rhet (s : String) (h1 : hit s cueDef = false) (h2 : hit s cueRhet = true) :
    classify s = some .rhetoric := by
  simp [classify, h1, h2]

theorem classify_val (s : String) (h1 : hit s cueDef = false) (h2 : hit s cueRhet = false)
    (h3 : hit s cueVal = true) : classify s = some .valueAxiom := by
  simp [classify, h1, h2, h3]

theorem classify_emp (s : String) (h1 : hit s cueDef = false) (h2 : hit s cueRhet = false)
    (h3 : hit s cueVal = false) (h4 : hit s cueEmp = true) :
    classify s = some .empirical := by
  simp [classify, h1, h2, h3, h4]

theorem classify_thm (s : String) (h1 : hit s cueDef = false) (h2 : hit s cueRhet = false)
    (h3 : hit s cueVal = false) (h4 : hit s cueEmp = false) (h5 : hit s cueThm = true) :
    classify s = some .theorem := by
  simp [classify, h1, h2, h3, h4, h5]

theorem classify_none (s : String) (h1 : hit s cueDef = false) (h2 : hit s cueRhet = false)
    (h3 : hit s cueVal = false) (h4 : hit s cueEmp = false) (h5 : hit s cueThm = false) :
    classify s = none := by
  simp [classify, h1, h2, h3, h4, h5]

-- 2. 穷尽性：只要命中，标签必在五类里
theorem classify_mem_kinds (s : String) (k : ClaimKind) (h : classify s = some k) :
    k ∈ kinds := by
  unfold classify at h
  by_cases h1 : hit s cueDef = true
  · rw [ite_eq_left h1] at h
    injection h with hk
    rw [← hk]; simp [kinds]
  · rw [ite_eq_right h1] at h
    by_cases h2 : hit s cueRhet = true
    · rw [ite_eq_left h2] at h
      injection h with hk
      rw [← hk]; simp [kinds]
    · rw [ite_eq_right h2] at h
      by_cases h3 : hit s cueVal = true
      · rw [ite_eq_left h3] at h
        injection h with hk
        rw [← hk]; simp [kinds]
      · rw [ite_eq_right h3] at h
        by_cases h4 : hit s cueEmp = true
        · rw [ite_eq_left h4] at h
          injection h with hk
          rw [← hk]; simp [kinds]
        · rw [ite_eq_right h4] at h
          by_cases h5 : hit s cueThm = true
          · rw [ite_eq_left h5] at h
            injection h with hk
            rw [← hk]; simp [kinds]
          · rw [ite_eq_right h5] at h
            simp at h

-- 3. 修辞不进证明
theorem classify_rhetoric_not_proof (s : String) (_h : classify s = some .rhetoric) :
    ClaimKind.rhetoric.proofBearing = false := by
  simp [ClaimKind.proofBearing]

-- 4. 整段拆解：句子列表 → 带标签列表（保序、保长）
structure Parsed where
  text : String
  kind : Option ClaimKind
deriving Repr

def decompose (xs : List String) : List Parsed :=
  xs.map (fun s => { text := s, kind := classify s })

theorem decompose_length (xs : List String) : (decompose xs).length = xs.length := by
  simp [decompose]

theorem decompose_text (xs : List String) : (decompose xs).map (·.text) = xs := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    simp only [decompose, List.map_cons]
    exact congrArg (fun l => s :: l) ih

theorem decompose_kinds (xs : List String) :
    ∀ p ∈ decompose xs, p.kind = none ∨ ∃ k, k ∈ kinds ∧ p.kind = some k := by
  intro p hp
  unfold decompose at hp
  rw [List.mem_map] at hp
  obtain ⟨s, _, rfl⟩ := hp
  cases h : classify s with
  | none => exact Or.inl rfl
  | some k => exact Or.inr ⟨k, classify_mem_kinds s k h, rfl⟩

-- 5. 拆解后的证明义务：只有标成定理的句子带证明义务
def Parsed.proofBearing (p : Parsed) : Bool :=
  match p.kind with
  | some k => k.proofBearing
  | none => false

theorem parsed_proofBearing_iff (p : Parsed) :
    p.proofBearing = true ↔ p.kind = some .theorem := by
  cases h : p.kind with
  | none => simp [Parsed.proofBearing, h]
  | some k => simp [Parsed.proofBearing, h, only_theorem_bears_proof]

-- 6. 样例（#eval 演示，不作证明）
#eval classify "效率是指产出与投入之比"        -- some .definition
#eval classify "效率优先！"                    -- some .rhetoric（修辞优先于价值词）
#eval classify "公平必须优先"                  -- some .valueAxiom
#eval classify "实验数据支持该结论"            -- some .empirical
#eval classify "由此推出结论"                  -- some .theorem
#eval classify "这是一句普通的话"              -- none（未识别，交人工）

#eval decompose ["效率是指产出与投入之比", "效率应当优先", "统计显示效率更高的组织活得更久",
                 "因此效率优先！", "大家行动起来"]

end IdeologyParse
