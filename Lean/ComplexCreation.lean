import CreationExtension

open scoped ENNReal BigOperators
namespace KlisseQ35

noncomputable section
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private abbrev Cℓ2 (α : Type*) := lp (fun _ : α => ℂ) 2
private abbrev Rℓ2 (α : Type*) := lp (fun _ : α => ℝ) 2

private def coordinateNorms {α : Type*} (f : Cℓ2 α) : Rℓ2 α :=
  ⟨fun i => ‖f i‖, (lp.memℓp f).norm⟩

private theorem coordinateNorms_norm {α : Type*} (f : Cℓ2 α) :
    ‖coordinateNorms f‖ = ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h : ‖coordinateNorms f‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    exact tsum_congr fun i => by
      change ‖‖f i‖‖ ^ (2 : ℝ≥0∞).toReal = _
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [ht, Real.rpow_two, Real.rpow_two] at h
  simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp h

/-- The same row bound controls the actual complex regular Hilbert space. -/
theorem complex_creation_operator {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset ι) (active : α → Finset ι)
    (hActive : ∀ w, active w ⊆ U) (move : ι → α ≃ α)
    (weight : α → ι → ℝ) (K : ℝ) (hK : 0 ≤ K) (hU : U.Nonempty)
    (hRow : ∀ w, ∑ x ∈ active w, (weight w x)^2 ≤ K / U.card) :
    ∃ A : Cℓ2 α →L[ℂ] Cℓ2 α,
      ‖A‖ ≤ Real.sqrt K ∧
        ∀ f w, A f w = ∑ x ∈ active w, (weight w x : ℂ) * f (move x w) := by
  obtain ⟨R, hR, hact⟩ := finite_creation_operator U active hActive move
    (fun w x => |weight w x|) K hK hU (by simpa only [sq_abs] using hRow)
  let act (f : Cℓ2 α) (w : α) := ∑ x ∈ active w, (weight w x : ℂ) * f (move x w)
  have hdom (f : Cℓ2 α) (w : α) : ‖act f w‖ ≤ R (coordinateNorms f) w := by
    rw [hact]
    unfold act
    calc
      _ ≤ ∑ x ∈ active w, ‖(weight w x : ℂ) * f (move x w)‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rfl
  let F : Cℓ2 α →ₗ[ℂ] Cℓ2 α :=
    { toFun := fun f => ⟨act f, (lp.memℓp (R (coordinateNorms f))).mono (hdom f)⟩
      map_add' := by
        intro f g
        ext w
        change (∑ x ∈ active w, (weight w x : ℂ) * (f (move x w) + g (move x w))) =
          act f w + act g w
        simp [act, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        ext w
        change (∑ x ∈ active w, (weight w x : ℂ) * (r * f (move x w))) = r * act f w
        simp [act, Finset.mul_sum, mul_left_comm] }
  have hb (f : Cℓ2 α) : ‖F f‖ ≤ Real.sqrt K * ‖f‖ := by
    calc
      _ ≤ ‖R (coordinateNorms f)‖ := lp.norm_mono (by norm_num) (fun w =>
        (hdom f w).trans (Real.le_norm_self _))
      _ ≤ ‖R‖ * ‖coordinateNorms f‖ := R.le_opNorm _
      _ ≤ _ := by rw [coordinateNorms_norm]; exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  exact ⟨F.mkContinuous (Real.sqrt K) hb,
    F.mkContinuous_norm_le (Real.sqrt_nonneg K) hb, fun _ _ => rfl⟩

/-- For real transition coefficients the complex adjoint transposes
the matrix in the delta basis, with the expected conjugation. -/
theorem complex_creation_adjoint {α : Type*} [DecidableEq α]
    (A : Cℓ2 α →L[ℂ] Cℓ2 α) (M : ℝ) (hA : ‖A‖ ≤ M) :
    ‖A - A.adjoint‖ ≤ 2*M ∧
      ∀ v w : α,
        ((-A.adjoint) (lp.single (E := fun _ : α => ℂ) 2 w 1)) v =
        -star (A (lp.single (E := fun _ : α => ℂ) 2 v 1) w) := by
  constructor
  · have h := norm_sub_le A A.adjoint
    rw [LinearIsometryEquiv.norm_map] at h
    linarith
  · intro v w
    have h := ContinuousLinearMap.adjoint_inner_left A
      (lp.single (E := fun _ : α => ℂ) 2 v 1)
      (lp.single (E := fun _ : α => ℂ) 2 w 1)
    rw [lp.inner_single_right, lp.inner_single_left] at h
    have hh := congrArg (fun z : ℂ => -star z) h
    change -(A.adjoint (lp.single (E := fun _ : α => ℂ) 2 w 1) v) = _
    simpa [RCLike.inner_apply] using hh

#print axioms complex_creation_operator
#print axioms complex_creation_adjoint
end
end KlisseQ35