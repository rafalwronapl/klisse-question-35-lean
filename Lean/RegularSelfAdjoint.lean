import BinaryLampSign

open ContinuousLinearMap
open scoped ENNReal
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem regularTranslation_adjoint {G : Type*} [Group G] (g : G) :
    (regularTranslation g).adjoint = regularTranslation g⁻¹ := by
  let e : RegularL2 G ≃ₗᵢ[ℂ] RegularL2 G := LinearIsometryEquiv.ofSurjective
    ⟨(regularTranslation g).toLinearMap, by
      intro f
      unfold regularTranslation
      exact LinearIsometry.norm_map _ _⟩
    (by
      intro f
      refine ⟨regularTranslation g⁻¹ f, ?_⟩
      ext x
      simp [regularTranslation_apply])
  rw [show (regularTranslation g).adjoint = (e : RegularL2 G →L[ℂ] RegularL2 G).adjoint from rfl,
    e.adjoint_eq_symm]
  ext1 f
  apply e.injective
  change e (e.symm f) = regularTranslation g (regularTranslation g⁻¹ f)
  rw [e.apply_symm_apply]
  ext x
  simp [regularTranslation_apply]

theorem regularSwitchAverage_selfAdjoint {Q : Type*} [Group Q] [DecidableEq Q] (U : Finset Q) :
    IsSelfAdjoint (regularSwitchAverage U) := by
  change star (regularSwitchAverage U) = regularSwitchAverage U
  unfold regularSwitchAverage regularFiniteSum
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hx : (lampSwitch x binarySwitch : Wreath BinaryLamp Q)⁻¹ = lampSwitch x binarySwitch := by
    apply inv_eq_of_mul_eq_one_left
    simpa using binary_toggle_involution x (1 : Wreath BinaryLamp Q)
  rw [star_smul, ContinuousLinearMap.star_eq_adjoint, regularTranslation_adjoint, hx]
  simp

#print axioms regularSwitchAverage_selfAdjoint
end KlisseQ35
