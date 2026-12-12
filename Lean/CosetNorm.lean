import CosetProduct
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped ENNReal
namespace KlisseQ35

noncomputable def lpTwoSection {ι α : Type*}
    (f : lp (fun _ : ι × α => ℂ) 2) (i : ι) : lp (fun _ : α => ℂ) 2 := by
  refine ⟨fun x => f (i,x), ?_⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr (((lp.memℓp f).summable hp).prod_factor i)

theorem lpTwo_norm_sq_sections {ι α : Type*} (f : lp (fun _ : ι × α => ℂ) 2) :
    ‖f‖^2 = ∑' i : ι, ‖lpTwoSection f i‖^2 := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := ((lp.memℓp f).summable hp).tsum_prod
  rw [← lp.norm_rpow_eq_tsum hp] at h
  simp only [hp2, Real.rpow_two] at h
  rw [h]
  apply tsum_congr
  intro i
  have hi := lp.norm_rpow_eq_tsum hp (lpTwoSection f i)
  simpa only [hp2, Real.rpow_two] using hi.symm

theorem lpTwo_norm_sections_le {ι α : Type*} (f g : lp (fun _ : ι × α => ℂ) 2)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, ‖lpTwoSection g i‖ ≤ M * ‖lpTwoSection f i‖) :
    ‖g‖ ≤ M * ‖f‖ := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hp2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have summableSections (v : lp (fun _ : ι × α => ℂ) 2) :
      Summable (fun i : ι => ‖lpTwoSection v i‖^2) := by
    have hv := ((lp.memℓp v).summable hp).prod
    refine hv.congr fun i => ?_
    have hi := lp.norm_rpow_eq_tsum hp (lpTwoSection v i)
    simpa only [hp2, Real.rpow_two] using hi.symm
  have hsq : ∀ i, ‖lpTwoSection g i‖^2 ≤ M^2 * ‖lpTwoSection f i‖^2 := by
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
  have hs := (summableSections g).tsum_le_tsum hsq ((summableSections f).mul_left (M^2))
  rw [tsum_mul_left, ← lpTwo_norm_sq_sections, ← lpTwo_norm_sq_sections, ← mul_pow] at hs
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hs

#print axioms lpTwo_norm_sections_le
end KlisseQ35