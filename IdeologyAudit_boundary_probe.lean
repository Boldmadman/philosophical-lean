/-!
# IdeologyAudit · 边界探针：把「不可证」写成真命题

思路：不把 `unprovedBoundary` 当字符串，而是给一个最小的公式语言 + 推演关系
`Derives`，用反模型证明「没有桥时 ¬F 推不出来」，并给出「有桥时推得出」的正例。
只证声性（soundness），足以支撑不可证结论；完备性不做。
-/

inductive F : Type
  | e | f | neg : F → F | imp : F → F → F
deriving Repr, DecidableEq

def Val := Bool × Bool

def Sat : Val → F → Prop
  | v, .e => v.1 = true
  | v, .f => v.2 = true
  | v, .neg φ => ¬ Sat v φ
  | v, .imp φ ψ => Sat v φ → Sat v ψ

inductive Derives : List F → F → Prop
  | hyp : φ ∈ Γ → Derives Γ φ
  | mp : Derives Γ (.imp φ ψ) → Derives Γ φ → Derives Γ ψ

theorem sound : Derives Γ φ → ∀ v, (∀ ψ ∈ Γ, Sat v ψ) → Sat v φ := by
  intro h
  induction h with
  | hyp hm => intro v hv; exact hv _ hm
  | mp _ _ ih1 ih2 => intro v hv; exact ih1 v hv (ih2 v hv)

theorem not_derives_neg_f : ¬ Derives [.e, .f] (.neg .f) := by
  intro h
  have hsat : Sat (true, true) (.neg .f) :=
    sound h (true, true) (by
      intro ψ hψ
      simp at hψ
      rcases hψ with rfl | rfl <;> simp [Sat])
  simp [Sat] at hsat

theorem derives_neg_f_with_bridge :
    Derives [.e, .imp .e (.neg .f)] (.neg .f) :=
  Derives.mp (φ := .e) (Derives.hyp (by simp)) (Derives.hyp (by simp))

#print axioms not_derives_neg_f
#print axioms derives_neg_f_with_bridge
