import CosetNorm
import Mathlib.Analysis.Normed.Operator.Extend

open scoped ENNReal
namespace KlisseQ35

noncomputable section
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem hpTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
private theorem toRealTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private abbrev H2 (α : Type*) := lp (fun _ : α => ℂ) 2

private theorem lpTwoSection_norm_le {ι α : Type*} (f : H2 (ι × α)) (i : ι) :
    ‖lpTwoSection f i‖ ≤ ‖f‖ := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  apply lp.norm_le_of_forall_sum_le hpTwo (norm_nonneg _)
  intro s
  let e : α ↪ ι × α := ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩
  simpa only [Finset.sum_map] using lp.sum_rpow_le_norm_rpow hpTwo f (s.map e)

private def insertSection {ι α : Type*} [DecidableEq ι] (i : ι) (f : H2 α) :
    H2 (ι × α) := by
  let g (x : ι × α) : ℂ := if x.1 = i then f x.2 else 0
  refine ⟨g, (memℓp_gen_iff hpTwo).mpr ?_⟩
  apply (summable_prod_of_nonneg (fun _ => by positivity)).mpr
  constructor
  · intro j
    by_cases h : j = i
    · simpa [g, h] using (lp.memℓp f).summable hpTwo
    · simp [g, h, Real.zero_rpow hpTwo.ne']
  · apply summable_of_ne_finset_zero (s := {i})
    intro j hj
    have h : j ≠ i := by simpa using hj
    simp [g, h, Real.zero_rpow hpTwo.ne']

private theorem insertSection_at {ι α : Type*} [DecidableEq ι]
    (i j : ι) (f : H2 α) :
    lpTwoSection (insertSection i f) j = if j = i then f else 0 := by
  by_cases h : j = i
  · subst j
    rw [if_pos rfl]
    ext x
    change (if i = i then f x else 0) = f x
    simp
  · rw [if_neg h]
    ext x
    change (if j = i then f x else 0) = 0
    simp [h]

private theorem insertSection_norm {ι α : Type*} [DecidableEq ι] (i : ι) (f : H2 α) :
    ‖insertSection i f‖ = ‖f‖ := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h : ‖insertSection i f‖^2 = ‖f‖^2 := by
    rw [lpTwo_norm_sq_sections]
    simp_rw [insertSection_at]
    rw [tsum_eq_single i]
    · simp
    · intro j hj
      simp [hj]
  simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

/-- An operator acting by the same block on every coset has precisely
the norm of that block. -/
theorem lpTwo_block_operator_norm {ι α : Type*} [Nonempty ι]
    (T : H2 (ι × α) →L[ℂ] H2 (ι × α)) (B : H2 α →L[ℂ] H2 α)
    (action : ∀ f i, lpTwoSection (T f) i = B (lpTwoSection f i)) :
    ‖T‖ = ‖B‖ := by
  classical
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  apply le_antisymm
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro f
    apply lpTwo_norm_sections_le f (T f) ‖B‖ (norm_nonneg _)
    intro i
    rw [action]
    exact B.le_opNorm _
  · let i : ι := Classical.choice inferInstance
    apply B.opNorm_le_bound (norm_nonneg _)
    intro f
    have h : lpTwoSection (T (insertSection i f)) i = B f := by
      rw [action, insertSection_at]
      simp
    rw [← h, ← insertSection_norm i f]
    exact (lpTwoSection_norm_le _ _).trans (T.le_opNorm _)

#print axioms lpTwo_block_operator_norm
end
end KlisseQ35