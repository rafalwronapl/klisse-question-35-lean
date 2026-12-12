import ComplexCreation
import RegularSubgroupNorm
import Mathlib.Algebra.Star.BigOperators

open scoped ENNReal BigOperators
namespace KlisseQ35

noncomputable section
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {Q : Type*} [Group Q] [DecidableEq Q]
private abbrev W := Wreath BinaryLamp Q
private abbrev V := lp (fun _ : W (Q := Q) => ℂ) 2

private noncomputable def toggle (x : Q) (w : W (Q := Q)) :=
  lampSwitch x binarySwitch * w

private noncomputable def jump {S : Set (W (Q := Q))} (L : WordLength S)
    (U : Finset Q) (w : W (Q := Q)) (x : Q) : ℝ :=
  ((L.length w : ℝ) - L.length (toggle x w)) / U.card

/-- Matrix coefficient of the word-length commutator with the average
of binary switches, written in the delta basis. -/
noncomputable def binaryCommutatorEntry {S : Set (W (Q := Q))}
    (L : WordLength S) (U : Finset Q) (w v : W (Q := Q)) : ℂ := by
  classical
  exact ∑ x ∈ U, if toggle x w = v then (jump L U w x : ℂ) else 0

theorem binaryCommutator_bounded [DecidableEq (W (Q := Q))] {S : Set (W (Q := Q))}
    (L : WordLength S) (U : Finset Q) (hU : U.Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (row : ∀ w, creationRowSq L U w ≤ K / U.card) :
    ∃ B : V (Q := Q) →L[ℂ] V (Q := Q),
      ‖B‖ ≤ 2 * Real.sqrt K ∧
      ∀ w v : W (Q := Q),
        B (lp.single (E := fun _ : W (Q := Q) => ℂ) 2 v 1) w =
          binaryCommutatorEntry L U w v := by
  classical
  obtain ⟨A, hA, happly⟩ := complex_creation_operator U
    (fun w : W (Q := Q) => U.filter (fun x => config w x ≠ 1))
    (fun _ => Finset.filter_subset _ _)
    (fun x => Equiv.mulLeft (lampSwitch x binarySwitch)) (jump L U) K hK hU row
  obtain ⟨hnorm, hadj⟩ := complex_creation_adjoint A (Real.sqrt K) hA
  refine ⟨A - A.adjoint, hnorm, ?_⟩
  let δ (v : W (Q := Q)) : V (Q := Q) := lp.single 2 v 1
  have ha (w v : W (Q := Q)) : A (δ v) w =
      ∑ x ∈ U, if config w x ≠ 1 ∧ toggle x w = v then (jump L U w x : ℂ) else 0 := by
    rw [happly, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hw : config w x ≠ 1
    · by_cases hv : toggle x w = v
      · change (if config w x ≠ 1 then (jump L U w x : ℂ) * δ v (toggle x w) else 0) = _
        rw [if_pos hw, if_pos ⟨hw, hv⟩, hv]
        simp [δ, lp.coeFn_single, Pi.single_apply]
      · change (if config w x ≠ 1 then (jump L U w x : ℂ) * δ v (toggle x w) else 0) = _
        simp [hw, hv, δ, lp.coeFn_single, Pi.single_apply]
    · simp [hw]
  intro w v
  change A (δ v) w + ((-A.adjoint) (δ v)) w = _
  rw [hadj w v, ha w v, ha v w]
  unfold binaryCommutatorEntry
  rw [star_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hrev : toggle x v = w ↔ toggle x w = v := by
    constructor <;> intro h
    · rw [← h]
      exact binary_toggle_involution x v
    · rw [← h]
      exact binary_toggle_involution x w
  by_cases ht : toggle x w = v
  · have hm : config v x ≠ 1 ↔ config w x = 1 := by
      rw [← ht]
      exact binary_toggle_lit x w
    have hj : jump L U v x = -jump L U w x := by
      unfold jump
      rw [← ht]
      change ((L.length (toggle x w) : ℝ) - L.length (toggle x (toggle x w))) / U.card = _
      rw [show toggle x (toggle x w) = w from binary_toggle_involution x w, ← neg_div, neg_sub]
    by_cases hw : config w x = 1
    · simp [hw, ht, hrev.mpr ht, hm.mpr hw, hj]
    · have hv : ¬ config v x ≠ 1 := fun h => hw (hm.mp h)
      simp [hw, hv, ht]
  · have hv : toggle x v ≠ w := fun h => ht (hrev.mp h)
    simp [ht, hv]

noncomputable def regularSwitchAverage (U : Finset Q) :
    V (Q := Q) →L[ℂ] V (Q := Q) :=
  regularFiniteSum U (fun _ => ((U.card : ℂ)⁻¹))
    (fun x => lampSwitch x binarySwitch)

/-- The entry used in the operator estimate is the actual regular
commutator on a delta vector. -/
theorem binaryCommutatorEntry_regular [DecidableEq (W (Q := Q))]
    {S : Set (W (Q := Q))} (L : WordLength S) (U : Finset Q) (w v : W (Q := Q)) :
    binaryCommutatorEntry L U w v =
      (L.length w : ℂ) * regularSwitchAverage U (lp.single (E := fun _ : W (Q := Q) => ℂ) 2 v 1) w -
      regularSwitchAverage U ((L.length v : ℂ) • lp.single (E := fun _ : W (Q := Q) => ℂ) 2 v 1) w := by
  classical
  unfold binaryCommutatorEntry regularSwitchAverage
  rw [regularFiniteSum_apply, regularFiniteSum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have he : (lampSwitch x binarySwitch : W (Q := Q))⁻¹ = lampSwitch x binarySwitch := by
    apply inv_eq_of_mul_eq_one_left
    simpa using binary_toggle_involution x (1 : W (Q := Q))
  rw [he]
  by_cases h : toggle x w = v
  · have hh : lampSwitch x binarySwitch * w = v := h
    simp [lp.coeFn_single, Pi.single_apply, h, hh, jump, toggle, Complex.ofReal_div,
      Complex.ofReal_sub, div_eq_mul_inv] <;> ring
  · have hh : lampSwitch x binarySwitch * w ≠ v := h
    simp [lp.coeFn_single, Pi.single_apply, h, hh, Ne.symm hh]

#print axioms binaryCommutatorEntry_regular

#print axioms binaryCommutator_bounded
end
end KlisseQ35