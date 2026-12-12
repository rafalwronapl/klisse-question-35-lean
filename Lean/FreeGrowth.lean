import LampPacking
import Mathlib.GroupTheory.FreeGroup.Basic

namespace KlisseQ35

private theorem freeGrid_injective :
    Function.Injective (fun ij : ℕ × ℕ =>
      FreeGroup.of (false : Bool) ^ ij.1 * FreeGroup.of true ^ ij.2) := by
  let ab := FreeGroup.lift (fun b : Bool =>
    Multiplicative.ofAdd (if b then ((0, 1) : ℤ × ℤ) else (1, 0)))
  intro i j h
  have he := congrArg (fun x => Multiplicative.toAdd (ab x)) h
  simp [ab, map_mul, map_pow] at he
  exact Prod.ext (by exact_mod_cast he.1) (by exact_mod_cast he.2)

theorem wordBall_quadratic_of_free_embedding {Q : Type*} [Group Q] [DecidableEq Q]
    {T : Set Q} (B : WordLength T) (hT : T.Finite)
    (e : FreeGroup Bool →* Q) (he : Function.Injective e) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ,
      c * (1 + (r : ℝ))^2 ≤ (wordBall hT 1 r).card := by
  let a := e (FreeGroup.of false)
  let b := e (FreeGroup.of true)
  let C := B.length a + B.length b + 1
  have hC : 0 < C := by dsimp [C]; omega
  have hp (x : Q) (n : ℕ) : B.length (x^n) ≤ n * B.length x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (B.mul_le _ _).trans (Nat.add_le_add_right ih _)
  let f := fun ij : ℕ × ℕ => e (FreeGroup.of false ^ ij.1 * FreeGroup.of true ^ ij.2)
  have hf : Function.Injective f := he.comp freeGrid_injective
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨((C : ℝ)^2)⁻¹, by positivity, ?_⟩
  intro r
  let n := r / C
  have hm : n * C ≤ r := Nat.div_mul_le_self r C
  have hn : r + 1 ≤ (n + 1) * C := by
    have hh := Nat.mod_add_div r C
    have hl := Nat.mod_lt r hC
    rw [Nat.add_mul, one_mul]
    rw [Nat.mul_comm C (r / C)] at hh
    change r % C + n * C = r at hh
    omega
  let grid := (Finset.range (n+1)).product (Finset.range (n+1))
  have hs : grid.map ⟨f, hf⟩ ⊆ wordBall hT 1 r := by
    intro x hx
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hi' : i ≤ n := by simpa using hi
    have hj' : j ≤ n := by simpa using hj
    apply (mem_wordBall B hT 1 _ r).mpr
    change B.length (1⁻¹ * f (i,j)) ≤ r
    simp only [inv_one, one_mul, f, map_mul, map_pow]
    change B.length (a^i * b^j) ≤ r
    calc
      _ ≤ B.length (a^i) + B.length (b^j) := B.mul_le _ _
      _ ≤ n * B.length a + n * B.length b :=
        Nat.add_le_add ((hp a i).trans (Nat.mul_le_mul_right _ hi'))
          ((hp b j).trans (Nat.mul_le_mul_right _ hj'))
      _ ≤ n * C := by simp [C, Nat.mul_add]
      _ ≤ r := hm
  have hc : (n+1)^2 ≤ (wordBall hT 1 r).card := by
    simpa [grid, pow_two] using Finset.card_le_card hs
  have hnr : (1 + (r : ℝ)) ≤ ((n : ℝ) + 1) * C := by exact_mod_cast (by omega : 1 + r ≤ (n + 1) * C)
  have hsq : (1 + (r : ℝ))^2 ≤ (((n : ℝ) + 1) * C)^2 := by gcongr
  have hcard : ((n : ℝ) + 1)^2 ≤ ((wordBall hT 1 r).card : ℝ) := by exact_mod_cast hc
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))

#print axioms wordBall_quadratic_of_free_embedding
end KlisseQ35