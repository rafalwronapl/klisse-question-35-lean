import LampPacking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace KlisseQ35

/-- Finite squared-norm estimate for an operator with a finite family of
injective transitions. Absent input coefficients are zero. -/
theorem finite_creation_l2 {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (rows cols : Finset α) (U : Finset ι) (active : α → Finset ι)
    (hActive : ∀ w, active w ⊆ U) (move : ι → α ≃ α)
    (weight : α → ι → ℝ) (input : α → ℝ)
    (hInput : ∀ v ∉ cols, input v = 0)
    (K : ℝ) (hK : 0 ≤ K) (hU : U.Nonempty)
    (hRow : ∀ w, ∑ x ∈ active w, (weight w x)^2 ≤ K / U.card) :
    (∑ w ∈ rows, (∑ x ∈ active w, weight w x * input (move x w))^2) ≤
      K * ∑ v ∈ cols, (input v)^2 := by
  classical
  let scale := K / (U.card : ℝ)
  have scales : 0 ≤ scale := by dsimp [scale]; positivity
  have moveBound (x : ι) :
      ∑ w ∈ rows, (input (move x w))^2 ≤ ∑ v ∈ cols, (input v)^2 := by
    let image := rows.map (move x).toEmbedding
    have equality : ∑ v ∈ image ∩ cols, (input v)^2 = ∑ v ∈ image, (input v)^2 := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro v hv hnot
      have hout : v ∉ cols := fun hc => hnot (Finset.mem_inter.mpr ⟨hv, hc⟩)
      simp [hInput v hout]
    calc
      _ = ∑ v ∈ image, (input v)^2 := by simp [image]
      _ = ∑ v ∈ image ∩ cols, (input v)^2 := equality.symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun v _ _ => sq_nonneg (input v))
  have rowBound (w : α) :
      (∑ x ∈ active w, weight w x * input (move x w))^2 ≤
        scale * ∑ x ∈ U, (input (move x w))^2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (active w) (weight w)
      (fun x => input (move x w))
    exact hcs.trans (mul_le_mul (hRow w)
      (Finset.sum_le_sum_of_subset_of_nonneg (hActive w) (fun x _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun x _ => sq_nonneg _) scales)
  calc
    _ ≤ ∑ w ∈ rows, scale * ∑ x ∈ U, (input (move x w))^2 :=
      Finset.sum_le_sum (fun w _ => rowBound w)
    _ = scale * (∑ x ∈ U, ∑ w ∈ rows, (input (move x w))^2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ scale * (∑ _x ∈ U, ∑ v ∈ cols, (input v)^2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => moveBound x) scales
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hCard : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
      dsimp [scale]
      field_simp [hCard]

#print axioms finite_creation_l2

end KlisseQ35