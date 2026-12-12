import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Complex.Basic

open Set Metric
namespace KlisseQ35

/-- Contractive unital functionals that are positive on the specified squares. -/
def weakStarStates {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (unit : A) (square : A → A) : Set (WeakDual ℂ A) :=
  {φ | ∀ a, ‖φ a‖ ≤ ‖a‖} ∩
    ({φ | φ unit = 1} ∩ ⋂ a, {φ | 0 ≤ (φ (square a)).re})

/-- The state-space compactness step for the weak-star topology. -/
theorem weakStarStates_isCompact {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] (unit : A) (square : A → A) :
    IsCompact (weakStarStates unit square) := by
  have eval (x : A) : Continuous (fun φ : WeakDual ℂ A => φ x) :=
    WeakBilin.eval_continuous _ _
  have hb : {φ : WeakDual ℂ A | ∀ a, ‖φ a‖ ≤ ‖a‖} =
      WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ A) 1 := by
    ext φ
    change (∀ a, ‖φ a‖ ≤ ‖a‖) ↔ φ.toStrongDual ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff]
    constructor
    · intro h
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by simpa using h a
    · intro h a
      exact (φ.toStrongDual.le_opNorm a).trans (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg a))
  unfold weakStarStates
  rw [hb]
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℂ A) 1).inter_right
  apply IsClosed.inter
  · exact isClosed_eq (eval unit) continuous_const
  · exact isClosed_iInter fun a => isClosed_le continuous_const (Complex.continuous_re.comp (eval (square a)))

#print axioms weakStarStates_isCompact
end KlisseQ35
