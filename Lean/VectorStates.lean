import WeakStarStates
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped InnerProductSpace
open ContinuousLinearMap
set_option backward.isDefEq.respectTransparency false
namespace KlisseQ35

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Evaluation of an operator in a vector. -/
noncomputable def vectorFunctional (u : E) : StrongDual ℂ (E →L[ℂ] E) :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E u)

theorem vectorFunctional_isState (u : E) (hu : ‖u‖ = 1) :
    (vectorFunctional u).toWeakDual ∈ weakStarStates
      (ContinuousLinearMap.id ℂ E) (fun T => T.adjoint.comp T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    change ‖⟪u, T u⟫_ℂ‖ ≤ ‖T‖
    calc
      _ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm _ _
      _ ≤ ‖T‖ := by simpa [hu] using T.le_opNorm u
  · change ⟪u, u⟫_ℂ = 1
    simpa [hu] using (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
  · apply Set.mem_iInter.mpr
    intro T
    change 0 ≤ (⟪u, T.adjoint (T u)⟫_ℂ).re
    rw [T.adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ)

theorem vectorFunctional_eigen (T : E →L[ℂ] E) (v : E) (hv : v ≠ 0)
    (z : ℂ) (he : T v = z • v) :
    ∃ φ ∈ weakStarStates (ContinuousLinearMap.id ℂ E) (fun A => A.adjoint.comp A), φ T = z := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let u := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu : ‖u‖ = 1 := by rw [show u = ((‖v‖⁻¹ : ℝ) : ℂ) • v from rfl, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  refine ⟨(vectorFunctional u).toWeakDual, vectorFunctional_isState u hu, ?_⟩
  change ⟪u, T u⟫_ℂ = z
  have he' : T u = z • u := by
    dsimp only [u]
    rw [map_smul, he, smul_comm]
  rw [he', inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp

#print axioms vectorFunctional_eigen
end KlisseQ35
