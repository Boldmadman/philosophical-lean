import IdeologyAudit

/-!
# IdeologyAudit · 多理论对比：auditA / auditB 的冲突定位形式化

待办③：把 `auditA`（效率优先）与 `auditB`（公平优先）的对比从文字层搬到形式层。

做的事：
1. 记录层：两条审计记录结构相同（五层标签序列一致），各只有一条承担证明义务的主张；
   差异不在推理层，只在价值公理的名字。
2. 语义层：`Comparison` 把「左边价值公理 E、右边价值公理 F、共享桥 Excludes E F」钉在一起。
   证：共享桥同一（可反向读）、两边公理不可同时成立、冲突对称。
3. 判决三分：桥成立时，四种取值里恰三种可共存（只 A／只 B／都不取），第四种（都取）不可能——
   冲突不在公理本身，也不在推理核，只在「公理 + 桥」的组合。
4. 对比结论仍是定理类主张：与 `IdeologyAudit` 的 `only_theorem_bears_proof` 接上。

纯 core Lean 4.36，零 sorry，无 axiom。
-/

namespace IdeologyCompare

/-- 对比记录：两条审计记录 + 各自的语义价值公理 + 双方共享的互斥桥。 -/
structure Comparison where
  left : Audit
  right : Audit
  leftAxiom : Prop
  rightAxiom : Prop
  bridge : Excludes leftAxiom rightAxiom

/-- 标准对比：左边 `auditA`（E），右边 `auditB`（F），共享桥 `Excludes E F`。 -/
def comparisonAB (E F : Prop) (bridge : Excludes E F) : Comparison :=
  { left := auditA, right := auditB, leftAxiom := E, rightAxiom := F, bridge := bridge }

-- 1. 记录层：结构相同，只差价值公理

/-- 两条审计记录的五层标签序列完全一致。 -/
theorem audits_same_kind_structure :
    auditA.claims.map (·.kind) = auditB.claims.map (·.kind) := rfl

/-- `auditA` 恰有一条定理类主张。 -/
theorem auditA_one_theorem_claim :
    (auditA.claims.filter (fun c => decide (c.kind = ClaimKind.theorem))).length = 1 := by
  decide

/-- `auditB` 恰有一条定理类主张。 -/
theorem auditB_one_theorem_claim :
    (auditB.claims.filter (fun c => decide (c.kind = ClaimKind.theorem))).length = 1 := by
  decide

/-- 承担证明义务的主张，在两条记录里都恰有一条（与 `only_theorem_bears_proof` 对齐）。 -/
theorem audits_one_proofBearing_claim :
    (auditA.claims.filter Claim.proofBearing).length = 1 ∧
    (auditB.claims.filter Claim.proofBearing).length = 1 := by
  decide

/-- 两条记录各只挂一条价值公理。 -/
theorem audits_one_valueAxiom_each :
    auditA.valueAxioms.length = 1 ∧ auditB.valueAxioms.length = 1 := by
  decide

-- 2. 语义层：共享桥同一，公理不可同取

/-- 对比冲突：两边价值公理不可同时成立。 -/
theorem comparison_no_joint (c : Comparison) : ¬ (c.leftAxiom ∧ c.rightAxiom) :=
  no_joint_theory c.leftAxiom c.rightAxiom c.bridge

/-- 冲突对称：左边成立右边就不成立，反之亦然。 -/
theorem comparison_conflict_symm (c : Comparison) :
    (c.leftAxiom → ¬ c.rightAxiom) ∧ (c.rightAxiom → ¬ c.leftAxiom) :=
  ⟨c.bridge, excludes_swap c.leftAxiom c.rightAxiom c.bridge⟩

/-- 共享桥同一：同一座桥可反向读，右边用同一座桥也能推出左边不成立。 -/
theorem comparison_shared_bridge (c : Comparison) :
    Excludes c.rightAxiom c.leftAxiom :=
  excludes_swap c.leftAxiom c.rightAxiom c.bridge

/-- 标准对比的结论：E 与 F 不可同取。 -/
theorem comparisonAB_no_joint (E F : Prop) (bridge : Excludes E F) :
    ¬ (E ∧ F) :=
  comparison_no_joint (comparisonAB E F bridge)

-- 3. 判决三分：桥成立时四种取值里恰三种可共存

/-- 只取 A：桥 + E + ¬F 相容。 -/
theorem only_A_consistent : ∃ E F : Prop, Excludes E F ∧ E ∧ ¬ F :=
  ⟨True, False, fun _ => id, trivial, id⟩

/-- 只取 B：桥 + ¬E + F 相容。 -/
theorem only_B_consistent : ∃ E F : Prop, Excludes E F ∧ ¬ E ∧ F :=
  ⟨False, True, fun h => h.elim, id, trivial⟩

/-- 两边都不取：桥空成立，相容。 -/
theorem neither_consistent : ∃ E F : Prop, Excludes E F ∧ ¬ E ∧ ¬ F :=
  ⟨False, False, fun h => h.elim, id, id⟩

/-- 判决三分：三种共存 + 第四种不可能。 -/
theorem verdict_trichotomy :
    (∃ E F : Prop, Excludes E F ∧ E ∧ ¬ F) ∧
    (∃ E F : Prop, Excludes E F ∧ ¬ E ∧ F) ∧
    (∃ E F : Prop, Excludes E F ∧ ¬ E ∧ ¬ F) ∧
    (∀ E F : Prop, Excludes E F → ¬ (E ∧ F)) :=
  ⟨only_A_consistent, only_B_consistent, neither_consistent,
   fun _ _ bridge => no_joint_theory _ _ bridge⟩

/-- 冲突只在「公理 + 桥」的组合：桥本身不裁决任何一条公理
（桥空成立时两边公理都可取假）。 -/
theorem bridge_alone_decides_nothing :
    ∃ E F : Prop, Excludes E F ∧ ¬ E ∧ ¬ F :=
  neither_consistent

-- 4. 对比结论仍是定理类主张

/-- 对比的结论命题 `¬ (E ∧ F)` 在审计记录里属定理类主张，承担证明义务。 -/
theorem comparison_conclusion_is_theorem :
    ClaimKind.theorem.proofBearing = true :=
  (only_theorem_bears_proof ClaimKind.theorem).2 rfl

/-- 修辞类主张（两边都有的口号）不承担证明义务。 -/
theorem comparison_rhetoric_not_proofBearing :
    ClaimKind.rhetoric.proofBearing = false := by
  decide

-- 5. 样例（#eval 演示，不作证明）
#eval auditA.claims.map (·.kind)
#eval auditB.claims.map (·.kind)
#eval (auditA.claims.filter Claim.proofBearing).length

end IdeologyCompare
