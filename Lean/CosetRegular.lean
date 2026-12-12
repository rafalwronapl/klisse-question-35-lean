import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators ENNReal
namespace KlisseQ35
variable {G : Type*} [Group G]

/-- Coordinates on the right coset H g. -/
def rightCosetCoordinates (H : Subgroup G) (g : G) :
    H ≃ {x : G // x * g⁻¹ ∈ H} where
  toFun h := ⟨(h : G) * g, by simpa [mul_assoc] using h.property⟩
  invFun x := ⟨x.val * g⁻¹, x.property⟩
  left_inv h := Subtype.ext (by simp [mul_assoc])
  right_inv x := Subtype.ext (by simp [mul_assoc])

theorem rightCoset_intertwines (H : Subgroup G) (g : G) (h k : H) :
    (rightCosetCoordinates H g (h * k)).val =
      (h : G) * (rightCosetCoordinates H g k).val := by
  change ((h : G) * (k : G)) * g = _
  exact mul_assoc _ _ _

theorem rightCoset_finite_isometry (H : Subgroup G) (g : G) (s : Finset H)
    (f : {x : G // x * g⁻¹ ∈ H} → ℝ) :
    (∑ x ∈ s.map (rightCosetCoordinates H g).toEmbedding, (f x)^2) =
      ∑ h ∈ s, (f (rightCosetCoordinates H g h))^2 := by
  simp

/-- Reindexing one coset by the subgroup on complex ℓ². -/
noncomputable def rightCosetPullback (H : Subgroup G) (g : G)
    (f : lp (fun _ : {x : G // x * g⁻¹ ∈ H} => ℂ) 2) :
    lp (fun _ : H => ℂ) 2 := by
  refine ⟨fun h => f (rightCosetCoordinates H g h), ?_⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  apply (memℓp_gen_iff hp).mpr
  exact (rightCosetCoordinates H g).summable_iff.mpr ((lp.memℓp f).summable hp)

theorem rightCosetPullback_norm (H : Subgroup G) (g : G)
    (f : lp (fun _ : {x : G // x * g⁻¹ ∈ H} => ℂ) 2) :
    ‖rightCosetPullback H g f‖ = ‖f‖ := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := (rightCosetCoordinates H g).tsum_eq
    (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)
  change (∑' h : H, ‖rightCosetPullback H g f h‖ ^ (2 : ℝ≥0∞).toReal) =
    (∑' x : {x : G // x * g⁻¹ ∈ H}, ‖f x‖ ^ (2 : ℝ≥0∞).toReal) at h
  rw [← lp.norm_rpow_eq_tsum hp, ← lp.norm_rpow_eq_tsum hp, hp2,
    Real.rpow_two, Real.rpow_two] at h
  simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

/-- A single right coset carries a copy of the subgroup's complex ℓ². -/
noncomputable def rightCosetLpEquiv (H : Subgroup G) (g : G) :
    lp (fun _ : {x : G // x * g⁻¹ ∈ H} => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : H => ℂ) 2 := by
  let e := rightCosetCoordinates H g
  let A : lp (fun _ : {x : G // x * g⁻¹ ∈ H} => ℂ) 2 →ₗᵢ[ℂ]
      lp (fun _ : H => ℂ) 2 :=
    { toLinearMap :=
        { toFun := rightCosetPullback H g
          map_add' := by intro f k; ext i; rfl
          map_smul' := by intro r f; ext i; rfl }
      norm_map' := rightCosetPullback_norm H g }
  apply LinearIsometryEquiv.ofSurjective A
  intro f
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let preimage : lp (fun _ : {x : G // x * g⁻¹ ∈ H} => ℂ) 2 :=
    ⟨fun x => f (e.symm x), (memℓp_gen_iff hp).mpr
      (e.symm.summable_iff.mpr ((lp.memℓp f).summable hp))⟩
  refine ⟨preimage, ?_⟩
  ext i
  change f (e.symm (e i)) = f i
  rw [e.symm_apply_apply]

#print axioms rightCosetLpEquiv

#print axioms rightCosetPullback_norm

#print axioms rightCoset_intertwines
#print axioms rightCoset_finite_isometry
end KlisseQ35