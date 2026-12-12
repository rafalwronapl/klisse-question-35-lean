import ReducedRegularAlgebra
import VectorStates

open ContinuousLinearMap
set_option backward.isDefEq.respectTransparency false
namespace KlisseQ35

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Restriction of an operator state to a unital star subalgebra. -/
theorem restrictOperatorState (A : StarSubalgebra ℂ (E →L[ℂ] E))
    (φ : WeakDual ℂ (E →L[ℂ] E))
    (hφ : φ ∈ weakStarStates (ContinuousLinearMap.id ℂ E) (fun T => T.adjoint.comp T)) :
    ∃ ψ ∈ weakStarStates (1 : A) (fun T => star T * T),
      ∀ T : A, ψ T = φ (T : E →L[ℂ] E) := by
  let L : A →L[ℂ] (E →L[ℂ] E) := A.toSubalgebra.toSubmodule.subtypeL
  let ψ := StrongDual.toWeakDual (φ.toStrongDual.comp L)
  refine ⟨ψ, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro T
    exact hφ.1 (T : E →L[ℂ] E)
  · exact hφ.2.1
  · apply Set.mem_iInter.mpr
    intro T
    exact Set.mem_iInter.mp hφ.2.2 (T : E →L[ℂ] E)

theorem subalgebra_state_of_eigen (A : StarSubalgebra ℂ (E →L[ℂ] E))
    (T : A) (v : E) (hv : v ≠ 0) (z : ℂ) (he : (T : E →L[ℂ] E) v = z • v) :
    ∃ ψ ∈ weakStarStates (1 : A) (fun a => star a * a), ψ T = z := by
  obtain ⟨φ, hφ, hT⟩ := vectorFunctional_eigen (T : E →L[ℂ] E) v hv z he
  obtain ⟨ψ, hψ, hrestrict⟩ := restrictOperatorState A φ hφ
  exact ⟨ψ, hψ, (hrestrict T).trans hT⟩

#print axioms subalgebra_state_of_eigen
end KlisseQ35
