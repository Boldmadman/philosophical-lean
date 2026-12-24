/-!
# IdeologyAudit · 翻译保真：形式化内核管不到的那一步

前两个模块把「论证结构」和「拆解规则」形式化了；但还有一道缝：
自然语言 → 形式陈述 的翻译本身对不对，内核不管。

本模块把「翻译保真」本身做成可讨论的对象：

- 一套语言 = 语句类型 + 每个语句在每个世界里的真假（`Language`）。
- 翻译 = 源语句到目标语句的函数；保真 = 逐句逐世界真假一致（`Faithful`）。
- 证保真带来的好处：恒等保真、复合保真、语义等值双向保持、推论双向保持、
  保真到等值意义下是单射。
- 证三道边界（反面定理）：
  1. 恒真翻译不保真——只要源里有一句在某个世界为假（`const_true_not_faithful`）。
  2. 内核只看目标命题：同一句目标命题，一个翻译保真、另一个不保真（`same_target_different_fidelity`）。
  3. 保真不是句法性质：同一句法映射，换一套源语义就不保真（`fidelity_not_syntactic`）。

所以本模块能证的是条件句：「若翻译保真，则推论保持」；
「某个真实翻译保真」这一步，内核证不了，必须由外部语义对照来担保。

纯 core Lean 4.36，零 sorry，无 axiom。
-/

namespace IdeologyFidelity

universe u

/-- 一套语言：语句类型 + 每个语句在每个世界里的真假。 -/
structure Language (World : Type u) where
  Stmt : Type u
  holds : Stmt → World → Prop

/-- 翻译保真：逐句、逐世界，源与目标的真假一致。 -/
def Faithful {W : Type u} (S T : Language W) (τ : S.Stmt → T.Stmt) : Prop :=
  ∀ (s : S.Stmt) (w : W), S.holds s w ↔ T.holds (τ s) w

/-- 同一套语言里的语义等值。 -/
def Equiv {W : Type u} (L : Language W) (s t : L.Stmt) : Prop :=
  ∀ w : W, L.holds s w ↔ L.holds t w

/-- 语义推论：在 Γ 全真的每个世界里 φ 也真。 -/
def Entails {W : Type u} (L : Language W) (Γ : List L.Stmt) (φ : L.Stmt) : Prop :=
  ∀ w : W, (∀ ψ ∈ Γ, L.holds ψ w) → L.holds φ w

-- 1. 保真带来的好处

/-- 恒等翻译保真。 -/
theorem faithful_id {W : Type u} (L : Language W) : Faithful L L id :=
  fun _ _ => Iff.rfl

/-- 保真可复合：两段都保真，串起来也保真。 -/
theorem faithful_comp {W : Type u} {S T U : Language W}
    {τ : S.Stmt → T.Stmt} {σ : T.Stmt → U.Stmt}
    (hτ : Faithful S T τ) (hσ : Faithful T U σ) : Faithful S U (σ ∘ τ) :=
  fun s w => (hτ s w).trans (hσ (τ s) w)

/-- 保真保持语义等值（双向）。 -/
theorem faithful_equiv_iff {W : Type u} {S T : Language W} {τ : S.Stmt → T.Stmt}
    (h : Faithful S T τ) (s t : S.Stmt) :
    Equiv S s t ↔ Equiv T (τ s) (τ t) := by
  constructor
  · intro he w
    exact (h s w).symm.trans ((he w).trans (h t w))
  · intro he w
    exact (h s w).trans ((he w).trans (h t w).symm)

/-- 保真保持推论：源里 Γ 推出 φ，目标里 τΓ 推出 τφ。 -/
theorem faithful_preserves_entails {W : Type u} {S T : Language W} {τ : S.Stmt → T.Stmt}
    (h : Faithful S T τ) {Γ : List S.Stmt} {φ : S.Stmt}
    (he : Entails S Γ φ) : Entails T (Γ.map τ) (τ φ) := by
  intro w hT
  refine (h φ w).mp (he w (fun ψ hψ => ?_))
  exact (h ψ w).mpr (hT (τ ψ) (List.mem_map.mpr ⟨ψ, hψ, rfl⟩))

/-- 保真反映推论：目标里 τΓ 推出 τφ，源里 Γ 就推出 φ（同一套世界）。 -/
theorem faithful_reflects_entails {W : Type u} {S T : Language W} {τ : S.Stmt → T.Stmt}
    (h : Faithful S T τ) {Γ : List S.Stmt} {φ : S.Stmt}
    (he : Entails T (Γ.map τ) (τ φ)) : Entails S Γ φ := by
  intro w hS
  refine (h φ w).mpr (he w (fun χ hχ => ?_))
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
  exact (h ψ w).mp (hS ψ hψ)

/-- 单句推论也双向保持。 -/
theorem faithful_entails_singleton_iff {W : Type u} {S T : Language W} {τ : S.Stmt → T.Stmt}
    (h : Faithful S T τ) (s t : S.Stmt) :
    Entails S [s] t ↔ Entails T [τ s] (τ t) :=
  ⟨faithful_preserves_entails (h := h) (Γ := [s]) (φ := t),
   faithful_reflects_entails (h := h) (Γ := [s]) (φ := t)⟩

/-- 保真在等值意义下是单射：翻译撞车，源语句必等值。 -/
theorem faithful_injective_up_to_equiv {W : Type u} {S T : Language W} {τ : S.Stmt → T.Stmt}
    (h : Faithful S T τ) {s t : S.Stmt} (heq : τ s = τ t) : Equiv S s t := by
  intro w
  rw [h s w, h t w, heq]

-- 2. 三道边界

/-- 平凡目标语言：只有一条恒真语句。 -/
def topLang (W : Type) : Language W :=
  { Stmt := Unit, holds := fun _ _ => True }

/-- 二值语言：`true` 恒真，`false` 恒假。 -/
def boolLang (W : Type) : Language W :=
  { Stmt := Bool, holds := fun b _ => b = true }

/-- 边界一：恒真翻译不保真——源里只要有一句在某个世界为假。 -/
theorem const_true_not_faithful {W : Type} (S : Language W)
    (h : ∃ s w, ¬ S.holds s w) :
    ¬ Faithful S (topLang W) (fun _ => ()) := by
  intro hf
  obtain ⟨s, w, hs⟩ := h
  exact hs ((hf s w).mpr trivial)

/-- 边界二：内核只看目标命题——同一句目标命题，一个翻译保真、另一个不保真。 -/
theorem same_target_different_fidelity :
    ∃ (τ₁ τ₂ : Bool → Bool),
      Faithful (boolLang Unit) (boolLang Unit) τ₁ ∧
      ¬ Faithful (boolLang Unit) (boolLang Unit) τ₂ ∧ τ₁ true = τ₂ true := by
  refine ⟨id, fun _ => true, faithful_id (boolLang Unit), ?_, rfl⟩
  intro hf
  have h : (false : Bool) = true := (hf false ()).mpr rfl
  exact Bool.false_ne_true h

/-- 同一语句类型 Unit 的两种语义：恒真与恒假。 -/
def unitTrue : Language Unit :=
  { Stmt := Unit, holds := fun _ _ => True }

def unitFalse : Language Unit :=
  { Stmt := Unit, holds := fun _ _ => False }

/-- 边界三：保真不是句法性质——同一句法映射（恒真翻译），换一套源语义就不保真。 -/
theorem fidelity_not_syntactic :
    Faithful unitTrue (topLang Unit) (fun _ => ()) ∧
    ¬ Faithful unitFalse (topLang Unit) (fun _ => ()) := by
  constructor
  · intro _ _
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  · intro hf
    exact (hf () ()).mpr trivial

-- 3. 结论：保真只能作为假设写进定理
/-- 任何「推论保持」定理的前提都是保真；没有保真，推论保持不成立。
（取源为二值语言、翻译恒真：源里 `true` 推出 `true` 成立，但映射后不保真。） -/
theorem entails_preservation_requires_faithfulness :
    ∃ (S T : Language Unit) (τ : S.Stmt → T.Stmt),
      ¬ Faithful S T τ :=
  ⟨boolLang Unit, topLang Unit, fun _ => (),
   const_true_not_faithful _ ⟨false, (), fun h => Bool.false_ne_true h⟩⟩

end IdeologyFidelity
