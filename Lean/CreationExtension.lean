import Q35Assembly
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

open scoped ENNReal
namespace KlisseQ35

noncomputable section

def finiteVectors (ι : Type*) [DecidableEq ι] : Submodule ℝ (lp (fun _ : ι => ℝ) 2) :=
  Submodule.span ℝ (Set.range (fun i : ι => lp.single (E := fun _ : ι => ℝ) 2 i (1 : ℝ)))

theorem finiteVectors_dense (ι : Type*) [DecidableEq ι] :
    DenseRange (finiteVectors ι).subtype := by
  classical
  intro f
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  apply (isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f))
  exact Filter.Eventually.of_forall fun s => subset_closure (by
    change (∑ i ∈ s, lp.single (E := fun _ : ι => ℝ) 2 i (f i)) ∈ LinearMap.range (finiteVectors ι).subtype
    rw [Submodule.range_subtype]
    apply Submodule.sum_mem
    intro i hi
    have h : lp.single (E := fun _ : ι => ℝ) 2 i (f i) = (f i) • lp.single (E := fun _ : ι => ℝ) 2 i (1 : ℝ) := by
      rw [← lp.single_smul]
      simp
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem extend_finite_vectors {ι : Type*} [DecidableEq ι]
    (A : finiteVectors ι →ₗ[ℝ] lp (fun _ : ι => ℝ) 2)
    (M : ℝ) (hM : 0 ≤ M) (h : ∀ x, ‖A x‖ ≤ M * ‖(x : lp (fun _ : ι => ℝ) 2)‖) :
    ∃ B : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2,
      ‖B‖ ≤ M ∧ ∀ x : finiteVectors ι, B x = A x := by
  let e := (finiteVectors ι).subtype
  exact ⟨A.extendOfNorm e,
    LinearMap.opNorm_extendOfNorm_le (finiteVectors_dense ι) hM h,
    LinearMap.extendOfNorm_eq (finiteVectors_dense ι) ⟨M, h⟩⟩

/-- A finite family of transitions acts boundedly on real ℓ² with the
same squared-norm bound as on finite restrictions. -/
theorem finite_creation_operator {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset ι) (active : α → Finset ι)
    (hActive : ∀ w, active w ⊆ U) (move : ι → α ≃ α)
    (weight : α → ι → ℝ) (K : ℝ) (hK : 0 ≤ K) (hU : U.Nonempty)
    (hRow : ∀ w, ∑ x ∈ active w, (weight w x)^2 ≤ K / U.card) :
    ∃ A : lp (fun _ : α => ℝ) 2 →L[ℝ] lp (fun _ : α => ℝ) 2,
      ‖A‖ ≤ Real.sqrt K ∧
        ∀ f w, A f w = ∑ x ∈ active w, weight w x * f (move x w) := by
  let V := lp (fun _ : α => ℝ) 2
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let act (f : V) (w : α) := ∑ x ∈ active w, weight w x * f (move x w)
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ht]; norm_num
  have bounds (f : V) (rows : Finset α) :
      ∑ w ∈ rows, (act f w)^2 ≤ K * ‖f‖^2 := by
    let cols := rows.biUnion fun w => (active w).image fun x => move x w
    let cut (x : α) := if x ∈ cols then f x else 0
    have hz : ∀ x ∉ cols, cut x = 0 := by intro x hx; simp [cut, hx]
    have same : ∀ w ∈ rows, ∀ x ∈ active w, cut (move x w) = f (move x w) := by
      intro w hw x hx
      have hm : move x w ∈ cols := Finset.mem_biUnion.mpr
        ⟨w, hw, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      simp [cut, hm]
    have h := finite_creation_l2 rows cols U active hActive move weight cut hz K hK hU hRow
    have hc : ∑ v ∈ cols, (cut v)^2 ≤ ‖f‖^2 := by
      calc
        _ = ∑ v ∈ cols, (f v)^2 := Finset.sum_congr rfl (fun x hx => by simp [cut, hx])
        _ ≤ _ := by
          simpa only [ht, Real.rpow_two, Real.norm_eq_abs, sq_abs] using lp.sum_rpow_le_norm_rpow hp f cols
    have hl : ∑ w ∈ rows, (act f w)^2 =
        ∑ w ∈ rows, (∑ x ∈ active w, weight w x * cut (move x w))^2 := by
      apply Finset.sum_congr rfl
      intro w hw
      congr 1
      exact Finset.sum_congr rfl (fun x hx => by rw [same w hw x hx])
    rw [hl]
    exact h.trans (mul_le_mul_of_nonneg_left hc hK)
  let F : V →ₗ[ℝ] V :=
    { toFun := fun f => ⟨act f, memℓp_gen' (C := K * ‖f‖^2) (fun s => by
        simpa only [ht, Real.rpow_two, Real.norm_eq_abs, sq_abs] using bounds f s)⟩
      map_add' := by
        intro f g
        ext w
        change (∑ x ∈ active w, weight w x * (f (move x w) + g (move x w))) =
          act f w + act g w
        simp [act, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r f
        ext w
        change (∑ x ∈ active w, weight w x * (r * f (move x w))) = r * act f w
        simp [act, Finset.mul_sum, mul_left_comm] }
  have hb (f : V) : ‖F f‖ ≤ Real.sqrt K * ‖f‖ := by
    apply lp.norm_le_of_forall_sum_le hp (by positivity)
    intro s
    rw [ht, Real.rpow_two, mul_pow, Real.sq_sqrt hK]
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using bounds f s
  exact ⟨F.mkContinuous (Real.sqrt K) hb,
    F.mkContinuous_norm_le (Real.sqrt_nonneg K) hb, fun _ _ => rfl⟩

#print axioms finite_creation_operator

section Binary
variable {Q : Type*} [Group Q]

private theorem binary_cases (a : BinaryLamp) : a = 1 ∨ a = binarySwitch := by
  revert a
  change ∀ a : ZMod 2, a = 0 ∨ a = 1
  decide +kernel

theorem binary_toggle_involution (x : Q) (w : Wreath BinaryLamp Q) :
    lampSwitch x binarySwitch * (lampSwitch x binarySwitch * w) = w := by
  have hi : binarySwitch⁻¹ = binarySwitch := by decide +kernel
  have hh := switch_inverse x binarySwitch
  rw [hi] at hh
  rw [← mul_assoc, hh, one_mul]

theorem binary_toggle_lit (x : Q) (w : Wreath BinaryLamp Q) :
    config (lampSwitch x binarySwitch * w) x ≠ 1 ↔ config w x = 1 := by
  have hn : binarySwitch ≠ 1 := by decide +kernel
  have hh : binarySwitch * binarySwitch = 1 := by decide +kernel
  rw [config_mul, switchCursor, inv_one, one_mul, switchConfig_same]
  rcases binary_cases (config w x) with h | h <;> rw [h] <;> simp [hn, hh]

/-- At each toggled site the removal coefficient is the negative of the
creation coefficient with input and output interchanged. -/
theorem binary_removal_coefficient {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (x : Q) (w : Wreath BinaryLamp Q) (N : ℝ) :
    (if config w x = 1 then
       ((L.length w : ℝ) - L.length (lampSwitch x binarySwitch * w)) / N else 0) =
    -(if config (lampSwitch x binarySwitch * w) x ≠ 1 then
       ((L.length (lampSwitch x binarySwitch * w) : ℝ) -
          L.length (lampSwitch x binarySwitch * (lampSwitch x binarySwitch * w))) / N else 0) := by
  classical
  simp only [binary_toggle_involution, binary_toggle_lit]
  split <;> simp [← neg_div, neg_sub]

theorem binary_creation_operator [DecidableEq Q] {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (U : Finset Q) (hU : U.Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (hRow : ∀ w, creationRowSq L U w ≤ K / U.card) :
    ∃ A : lp (fun _ : Wreath BinaryLamp Q => ℝ) 2 →L[ℝ]
          lp (fun _ : Wreath BinaryLamp Q => ℝ) 2,
      ‖A‖ ≤ Real.sqrt K ∧
      ∀ f w, A f w = ∑ x ∈ U.filter (fun x => config w x ≠ 1),
        (((L.length w : ℝ) - L.length (lampSwitch x binarySwitch * w)) / U.card) *
          f (lampSwitch x binarySwitch * w) := by
  classical
  exact finite_creation_operator U (fun w => U.filter (fun x => config w x ≠ 1))
    (fun _ => Finset.filter_subset _ _) (fun x => Equiv.mulLeft (lampSwitch x binarySwitch))
    (fun w x => ((L.length w : ℝ) - L.length (lampSwitch x binarySwitch * w)) / U.card)
    K hK hU hRow

/-- The negative adjoint has the transposed, negated coefficients in the
delta basis of real ℓ², and their sum has the required operator bound. -/
theorem real_creation_adjoint {ι : Type*} [DecidableEq ι]
    (A : lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2)
    (M : ℝ) (hA : ‖A‖ ≤ M) :
    ‖A - A.adjoint‖ ≤ 2*M ∧
      ∀ v w : ι,
        ((-A.adjoint) (lp.single (E := fun _ : ι => ℝ) 2 w 1)) v =
        -(A (lp.single (E := fun _ : ι => ℝ) 2 v 1) w) := by
  constructor
  · have h := norm_sub_le A A.adjoint
    rw [LinearIsometryEquiv.norm_map] at h
    linarith
  · intro v w
    have h := ContinuousLinearMap.adjoint_inner_left A
      (lp.single (E := fun _ : ι => ℝ) 2 v 1)
      (lp.single (E := fun _ : ι => ℝ) 2 w 1)
    rw [lp.inner_single_right, lp.inner_single_left] at h
    change -(A.adjoint (lp.single (E := fun _ : ι => ℝ) 2 w 1) v) = _
    simpa [Real.inner_apply] using congrArg Neg.neg h

#print axioms binary_creation_operator
#print axioms real_creation_adjoint

#print axioms binary_removal_coefficient
end Binary

#print axioms extend_finite_vectors
end
end KlisseQ35