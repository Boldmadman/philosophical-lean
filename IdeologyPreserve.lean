/-!
# IdeologyAudit · 转换下的保持：什么不变、什么可丢、最小代价

针对「系统改变表示/运行方式后，如何证明仍是原来的系统、仍能完成原承诺」的一组问题，
抽出最底层的一句：**转换要有一个双向的对应（Cover），目标可达性与不变量才跨得过去。**

四个问题在本模块的落点：

1. 什么性质必须保持？——目标可达性 `Solvable` 与不变量 `Invariant`；
   有 `Cover` 则两者双向传递（`solvable_iff`、`invariant_iff`）。
2. 什么信息可以安全丢失？——丢掉多少都行，只要还剩一个 `Cover`
   （每个抽象状态都有代表、每条抽象步都有实现、目标双向对应）。
   只有单向 `Sim` 不够：反例 `sim_not_enough` 里新系统「多出来」一条到目标的步，
   旧系统其实做不到。
3. 最小代价下界——可解与不可解的状态在任何正确抽象里必须分开（`separable_not_merged`），
   所以抽象的状态数至少要不小于「目标可达性」的区分度。
4. 资源不足时先丢什么——需要代价模型（预算格 + 每站消耗），本模块尚未形式化，留白。

纯 core Lean 4.36，零 sorry，无 axiom。
-/

namespace IdeologyPreserve

/-- 一个带目标的任务系统：状态、步进关系、初始状态、目标谓词。 -/
structure Sys where
  State : Type
  step : State → State → Prop
  init : State → Prop
  goal : State → Prop

/-- 从某个初始状态经有限步可达。 -/
inductive Reach (M : Sys) : M.State → Prop
  | start {s : M.State} : M.init s → Reach M s
  | step {s t : M.State} : Reach M s → M.step s t → Reach M t

/-- 从任意状态出发经有限步可达（含零步）。 -/
inductive StepStar (M : Sys) : M.State → M.State → Prop
  | refl (s : M.State) : StepStar M s s
  | step {s t u : M.State} : M.step s t → StepStar M t u → StepStar M s u

/-- 目标可达：承诺的事做得到。 -/
def Solvable (M : Sys) : Prop := ∃ s, Reach M s ∧ M.goal s

/-- 不变量：所有可达状态都满足 P。 -/
def Invariant (M : Sys) (P : M.State → Prop) : Prop := ∀ s, Reach M s → P s

/-- 从状态 s 出发还能到目标。 -/
def CanReachGoal (M : Sys) (s : M.State) : Prop :=
  ∃ t, StepStar M s t ∧ M.goal t

-- 1. 单向对应：新系统能模拟旧系统的每一步

/-- 单向对应：只要求旧系统的行为在新系统里都能走（初始化、步进、目标都向前保持）。 -/
structure Sim (A B : Sys) where
  map : A.State → B.State
  init_fwd : ∀ s, A.init s → B.init (map s)
  step_fwd : ∀ s t, A.step s t → B.step (map s) (map t)
  goal_fwd : ∀ s, A.goal s → B.goal (map s)

/-- 双向对应（Cover）：再加「新系统的每个初始状态、每条步、每个目标都有旧系统的来源」。 -/
structure Cover (A B : Sys) where
  map : A.State → B.State
  init_fwd : ∀ s, A.init s → B.init (map s)
  init_bwd : ∀ t, B.init t → ∃ s, A.init s ∧ map s = t
  step_fwd : ∀ s t, A.step s t → B.step (map s) (map t)
  step_bwd : ∀ s t', B.step (map s) t' → ∃ t, A.step s t ∧ map t = t'
  goal_fwd : ∀ s, A.goal s → B.goal (map s)
  goal_bwd : ∀ s, B.goal (map s) → A.goal s

theorem reach_map {A B : Sys} (C : Cover A B) {s : A.State} (h : Reach A s) :
    Reach B (C.map s) := by
  induction h with
  | start hi => exact Reach.start (C.init_fwd _ hi)
  | step _ hst ih => exact Reach.step ih (C.step_fwd _ _ hst)

theorem reach_of_map {A B : Sys} (C : Cover A B) {t : B.State} (h : Reach B t) :
    ∃ s, Reach A s ∧ C.map s = t := by
  induction h with
  | start hi =>
      obtain ⟨s, hs, rfl⟩ := C.init_bwd _ hi
      exact ⟨s, Reach.start hs, rfl⟩
  | step _ hst ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨t, ht, hmap⟩ := C.step_bwd _ _ hst
      exact ⟨t, Reach.step hs ht, hmap⟩

/-- 有双向对应，旧系统能完成的事新系统也能完成。 -/
theorem solvable_fwd {A B : Sys} (C : Cover A B) : Solvable A → Solvable B := by
  intro ⟨s, hr, hg⟩
  exact ⟨C.map s, reach_map C hr, C.goal_fwd s hg⟩

/-- 反过来也成立：新系统声称能完成，旧系统就能完成。 -/
theorem solvable_bwd {A B : Sys} (C : Cover A B) : Solvable B → Solvable A := by
  intro ⟨t, hr, hg⟩
  obtain ⟨s, hs, rfl⟩ := reach_of_map C hr
  exact ⟨s, hs, C.goal_bwd s hg⟩

/-- 目标可达性在双向对应下不变。 -/
theorem solvable_iff {A B : Sys} (C : Cover A B) : Solvable A ↔ Solvable B :=
  ⟨solvable_fwd C, solvable_bwd C⟩

/-- 不变量若被映射保持且反映，就在两边同时成立。 -/
theorem invariant_iff {A B : Sys} (C : Cover A B) (P : A.State → Prop) (Q : B.State → Prop)
    (hPQ : ∀ s, P s ↔ Q (C.map s)) : Invariant A P ↔ Invariant B Q := by
  constructor
  · intro hA t ht
    obtain ⟨s, hs, rfl⟩ := reach_of_map C ht
    exact (hPQ s).mp (hA s hs)
  · intro hB s hs
    exact (hPQ s).mpr (hB (C.map s) (reach_map C hs))

-- 2. 单向不够：新系统可以「多走一步」

/-- 只有单向对应不够：新系统多了一条到目标的步，旧系统其实做不到。 -/
theorem sim_not_enough :
    ∃ (A B : Sys) (_ : Sim A B), Solvable B ∧ ¬ Solvable A := by
  refine ⟨{ State := Bool, step := fun _ _ => False,
            init := fun b => b = false, goal := fun b => b = true },
          { State := Bool, step := fun a b => a = false ∧ b = true,
            init := fun b => b = false, goal := fun b => b = true },
          ⟨id, ?_, ?_, ?_⟩,
          ⟨true, Reach.step (Reach.start rfl) ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  · intro s hs
    exact hs
  · intro s t h
    exact h.elim
  · intro s hg
    exact hg
  · intro ⟨s, hr, hg⟩
    cases hr with
    | start hi => exact Bool.false_ne_true (hg.symm.trans hi).symm
    | step _ hstep => exact hstep

-- 3. 最小代价：可解与不可解的状态必须分开

theorem star_map {A B : Sys} (C : Cover A B) {s t : A.State}
    (h : StepStar A s t) : StepStar B (C.map s) (C.map t) := by
  induction h with
  | refl _ => exact StepStar.refl _
  | step hst _ ih => exact StepStar.step (C.step_fwd _ _ hst) ih

theorem star_lift {A B : Sys} (C : Cover A B) {s : A.State} {u v : B.State}
    (hu : C.map s = u) (h : StepStar B u v) :
    ∃ t, StepStar A s t ∧ C.map t = v := by
  induction h generalizing s with
  | refl _ => exact ⟨s, StepStar.refl s, hu⟩
  | step hst _ ih =>
      obtain ⟨t, hstep, hmap⟩ := C.step_bwd s _ (hu.symm ▸ hst)
      obtain ⟨t', hstar, hmap'⟩ := ih (s := t) hmap
      exact ⟨t', StepStar.step hstep hstar, hmap'⟩

/-- 目标可达性向前保持。 -/
theorem canReachGoal_map {A B : Sys} (C : Cover A B) {s : A.State}
    (h : CanReachGoal A s) : CanReachGoal B (C.map s) := by
  obtain ⟨t, hst, hg⟩ := h
  exact ⟨C.map t, star_map C hst, C.goal_fwd t hg⟩

/-- 目标可达性向后反映。 -/
theorem canReachGoal_lift {A B : Sys} (C : Cover A B) {s : A.State}
    (h : CanReachGoal B (C.map s)) : CanReachGoal A s := by
  obtain ⟨v, hst, hg⟩ := h
  obtain ⟨t, hstar, hmap⟩ := star_lift C rfl hst
  exact ⟨t, hstar, C.goal_bwd t (hmap.symm ▸ hg)⟩

/-- 正确抽象下，映射到同一个抽象状态的两个状态，目标可达性一致。 -/
theorem cover_same_class_canReach {A B : Sys} (C : Cover A B) {s s' : A.State}
    (h : C.map s = C.map s') : CanReachGoal A s ↔ CanReachGoal A s' := by
  constructor
  · intro hs
    apply canReachGoal_lift C
    rw [← h]
    exact canReachGoal_map C hs
  · intro hs'
    apply canReachGoal_lift C
    rw [h]
    exact canReachGoal_map C hs'

/-- 最小代价下界：可解与不可解的状态，在任何正确抽象里都必须分开。 -/
theorem separable_not_merged {A B : Sys} (C : Cover A B) {s s' : A.State}
    (h1 : CanReachGoal A s) (h2 : ¬ CanReachGoal A s') : C.map s ≠ C.map s' := by
  intro heq
  exact h2 ((cover_same_class_canReach C heq).mp h1)

end IdeologyPreserve
