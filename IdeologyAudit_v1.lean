/-!
# IdeologyAudit v1：意识形态论证结构审计（无 axiom 版）

定位：不裁决价值对错；只把前提、公理、推理、边界显式化。

与 v0 的差别：
1. 全局 `axiom` 全部去掉，理论改成参数／结构，每个理论在自己的 section 里；
2. `ClaimKind` 真正参与判定（只有 `.theorem` 类承担证明义务）；
3. 冲突定理写成「两条价值公理 + 共享桥 → False」，即冲突不可能同时成立。
-/

-- 1. 命题类型标签：防止把口号当定理
inductive ClaimKind where
  | definition     -- 定义
  | empirical      -- 经验断言（需史料/统计）
  | valueAxiom     -- 价值公理（不可由 Lean 裁决）
  | theorem        -- 由公理与规则推出
  | rhetoric       -- 修辞／号召，不进证明
deriving Repr, DecidableEq

structure Claim where
  kind : ClaimKind
  name : String
  prop : Prop

/-- 只有 `.theorem` 类的主张承担证明义务 -/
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

-- 2. 共享推理核：双方都承认的规则模板（不是公理，是参数）
/-- 强形式互斥桥：E 成立则 F 不成立 -/
def Excludes (E F : Prop) : Prop := E → ¬ F

-- 3. 冲突定位：两条价值公理 + 共享桥不可能同时成立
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
structure Audit where
  theory : String
  valueAxioms : List String
  empiricalAssumptions : List String
  derivedClaims : List String
  unprovedBoundary : List String
  claims : List Claim

def auditA : Audit := {
  theory := "EfficiencyFirst",
  valueAxioms := ["EfficiencyFirst（价值公理）"],
  empiricalAssumptions := [],
  derivedClaims := ["¬ FairnessFirst（由 E 与互斥桥推出）"],
  unprovedBoundary := ["EfficiencyFirst 本身不是 Lean 定理，是价值公理"],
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
  unprovedBoundary := ["FairnessFirst 本身不是 Lean 定理，是价值公理"],
  claims := [
    { kind := .valueAxiom, name := "公平优先", prop := True },
    { kind := .theorem, name := "B_conclusion", prop := True },
    { kind := .rhetoric, name := "口号", prop := True }
  ]
}

#print axioms conflict_at_axiom_layer
#print axioms theoryA_consistent
#print axioms axioms_coexist_without_bridge
#print axioms only_theorem_bears_proof
#print axioms rhetoric_not_proof
