import PackingArithmetic
import SwitchLengthJump
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace KlisseQ35

variable {Q D : Type*} [Group Q] [Group D]
variable {T : Set Q}

theorem wordDistance_pos_of_ne (B : WordLength T) {x y : Q} (h : x ≠ y) :
    0 < wordDistance B x y := by
  by_contra hn
  have hz : B.length (x⁻¹ * y) = 0 := by
    unfold wordDistance at hn
    omega
  obtain ⟨word, hprod, _, hlen⟩ := B.shortest (x⁻¹ * y)
  have he : word = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
  have hxy : x⁻¹ * y = 1 := by simpa [he] using hprod.symm
  exact h (by calc
    x = x * (x⁻¹ * y) := by rw [hxy, mul_one]
    _ = y := by group)

/-- Every integer distance along a shortest base word is attained. -/
theorem wordDistance_geodesic (B : WordLength T) (x h : Q) (k : ℕ)
    (hk : k ≤ wordDistance B x h) :
    ∃ z, wordDistance B x z = k ∧ wordDistance B z h = wordDistance B x h - k := by
  obtain ⟨word, hp, hw, hl⟩ := B.shortest (x⁻¹ * h)
  let pre := word.take k
  let tail := word.drop k
  let z := x * pre.prod
  have ha : pre ++ tail = word := List.take_append_drop k word
  have hplen : pre.length = k := by
    have hlk : k ≤ word.length := by simpa [wordDistance, hl] using hk
    simp [pre, min_eq_left hlk]
  have htlen : tail.length = wordDistance B x h - k := by simp [tail, wordDistance, hl]
  have hp0 : wordDistance B x z = B.length pre.prod := by
    simp [wordDistance, z, ← mul_assoc]
  have hmul : pre.prod * tail.prod = x⁻¹ * h := by rw [← List.prod_append, ha, hp]
  have ht0 : wordDistance B z h = B.length tail.prod := by
    have he : z⁻¹ * h = tail.prod := by
      have hh : z * tail.prod = h := by
        dsimp [z]
        rw [mul_assoc, hmul, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [← hh, ← mul_assoc, inv_mul_cancel, one_mul]
    simp [wordDistance, he]
  have h₁ := B.le_word pre (fun a ha => hw a (List.mem_of_mem_take ha))
  have h₂ := B.le_word tail (fun a ha => hw a (List.mem_of_mem_drop ha))
  have h₃ := wordDistance_triangle B x z h
  exact ⟨z, by omega, by omega⟩

private def wordsBall [DecidableEq Q] (generators : Finset Q) : ℕ → Finset Q
  | 0 => {1}
  | n + 1 => (insert 1 generators).biUnion (fun a => (wordsBall generators n).image (a * ·))

private theorem mem_wordsBall [DecidableEq Q] (B : WordLength T) (hT : T.Finite)
    (n : ℕ) (g : Q) : g ∈ wordsBall hT.toFinset n ↔ B.length g ≤ n := by
  induction n generalizing g with
  | zero =>
    simp only [wordsBall, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      exact B.one_length
    · intro hg
      obtain ⟨word, hp, _, hlen⟩ := B.shortest g
      have he := List.length_eq_zero_iff.mp (hlen.trans hg)
      simpa [he] using hp.symm
  | succ n ih =>
    simp only [wordsBall, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have hB := (ih b).mp hb
      have hA : B.length a ≤ 1 := by
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simp
        · simpa using B.le_word [a] (by simpa using hT.mem_toFinset.mp ha)
      exact (B.mul_le a b).trans (by omega)
    · intro hg
      obtain ⟨word, hw, hS, hlen⟩ := B.shortest g
      cases word with
      | nil =>
        have he : g = 1 := by simpa using hw.symm
        subst g
        exact ⟨1, Finset.mem_insert_self _ _, 1, (ih 1).mpr (by simp), by simp⟩
      | cons a word =>
        refine ⟨a, Finset.mem_insert_of_mem (hT.mem_toFinset.mpr (hS a (by simp))), word.prod,
          (ih word.prod).mpr ?_, by simpa using hw⟩
        have hle := B.le_word word (fun z hz => hS z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons] at hlen
        omega

/-- Finite word balls, with membership given by word distance. -/
noncomputable def wordBall [DecidableEq Q] (hT : T.Finite)
    (x : Q) (r : ℕ) : Finset Q :=
  (wordsBall hT.toFinset r).map (Equiv.mulLeft x).toEmbedding

theorem mem_wordBall [DecidableEq Q] (B : WordLength T) (hT : T.Finite)
    (x z : Q) (r : ℕ) : z ∈ wordBall hT x r ↔ wordDistance B x z ≤ r := by
  unfold wordBall
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, e⟩
    change x * a = z at e
    rw [← e]
    simpa [wordDistance, ← mul_assoc] using (mem_wordsBall B hT r a).mp ha
  · intro h
    exact ⟨x⁻¹ * z, (mem_wordsBall B hT r _).mpr h, by
      change x * (x⁻¹ * z) = z
      group⟩

@[simp] theorem wordBall_card [DecidableEq Q] (hT : T.Finite)
    (x : Q) (r : ℕ) : (wordBall hT x r).card = (wordBall hT 1 r).card := by
  simp [wordBall]

/-- Finite-ball packing under the named uniform quadratic lower bound. -/
theorem lamp_ball_packing [DecidableEq Q] (B : WordLength T)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T)
    (ball : Q → ℕ → Finset Q)
    (hball : ∀ z x r, z ∈ ball x r ↔ wordDistance B x z ≤ r)
    (c : ℝ) (hc : 0 < c)
    (hgrowth : ∀ (x : Q) (s : ℕ), c * (1 + (s : ℝ))^2 ≤ (ball x s).card)
    (h : Q) (R : ℕ) (hh : wordDistance B h 1 = 4 * R)
    (w : Wreath D Q) (F : Finset Q)
    (hF : ∀ x ∈ F, x ∈ ball h R ∧ config w x ≠ 1) :
    (∑ x ∈ F, (1 + 2 * (switchDistance (wordDistance B) x w : ℝ))^2) ≤
      144 * (ball h R).card / c := by
  classical
  let δ := fun x => switchDistance (wordDistance B) x w
  let s := fun x => δ x / 6
  have hD (x : Q) (hx : x ∈ F) : δ x ≤ 5 * R := by
    have h₁ := switchDistance_min (wordDistance B) x 1 w (Or.inl rfl)
    have h₂ := wordDistance_triangle B x h 1
    have h₃ : wordDistance B x h ≤ R := by
      rw [wordDistance_symm B hT x h]
      exact (hball x h R).mp (hF x hx).1
    change δ x ≤ wordDistance B x 1 at h₁
    omega
  have hsmall (x : Q) (hx : x ∈ F) : s x ≤ R := by
    have h₁ := hD x hx
    dsimp [s]
    omega
  have suitable (x : Q) (hx : x ∈ F) :
      ∃ z, ball z (s x) ⊆ ball h R ∧ ball z (s x) ⊆ ball x (2 * s x) := by
    obtain ⟨z, hz₁, hz₂⟩ := wordDistance_geodesic B x h (min (s x) (wordDistance B x h))
      (min_le_right _ _)
    have h₀ : wordDistance B x h ≤ R := by
      rw [wordDistance_symm B hT x h]
      exact (hball x h R).mp (hF x hx).1
    have hf := shiftedBallFits R (wordDistance B x h) h₀ (s x) (hsmall x hx)
    refine ⟨z, ?_, ?_⟩
    · intro a ha
      apply (hball _ _ _).mpr
      have hb := (hball _ _ _).mp ha
      have ht := wordDistance_triangle B h z a
      rw [wordDistance_symm B hT h z, hz₂] at ht
      omega
    · intro a ha
      apply (hball _ _ _).mpr
      have hb := (hball _ _ _).mp ha
      have ht := wordDistance_triangle B x z a
      omega
  let centre (x : Q) : Q := if hx : x ∈ F then (suitable x hx).choose else x
  let inner (x : Q) : Finset Q := ball (centre x) (s x)
  have hsub (x : Q) (hx : x ∈ F) :
      inner x ⊆ ball h R ∧ inner x ⊆ ball x (2 * s x) := by
    simpa [inner, centre, hx] using (suitable x hx).choose_spec
  have hdj : (↑F : Set Q).PairwiseDisjoint inner := by
    intro x hx y hy hxy
    change Disjoint (inner x) (inner y)
    rw [Finset.disjoint_left]
    intro a hax hay
    have hdpos := wordDistance_pos_of_ne B hxy
    have hdx : δ x ≤ wordDistance B x y := switchDistance_min (wordDistance B) x y w
      (Or.inr (Or.inr ⟨Ne.symm hxy, (hF y hy).2⟩))
    have hdy : δ y ≤ wordDistance B x y := by
      rw [wordDistance_symm B hT x y]
      exact switchDistance_min (wordDistance B) y x w (Or.inr (Or.inr ⟨hxy, (hF x hx).2⟩))
    have harith := packingRadiiDisjoint (δ x) (δ y) (wordDistance B x y) hdpos hdx hdy
    have ha₁ := (hball a x _).mp ((hsub x hx).2 hax)
    have ha₂ := (hball a y _).mp ((hsub y hy).2 hay)
    have htri := wordDistance_triangle B x a y
    rw [wordDistance_symm B hT a y] at htri
    change 2 * s x + 2 * s y < wordDistance B x y at harith
    omega
  have hcount : ∑ x ∈ F, (inner x).card ≤ (ball h R).card := by
    rw [← Finset.card_biUnion hdj]
    exact Finset.card_le_card (by
      intro a ha
      obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp ha
      exact (hsub x hx).1 hax)
  have hg (x : Q) (hx : x ∈ F) :
      c * (1 + 2 * (δ x : ℝ))^2 ≤ 144 * (inner x).card := by
    have hjump : 1 + 2 * (δ x : ℝ) ≤ 12 * (1 + (s x : ℝ)) := by
      exact_mod_cast packingJumpBound (δ x)
    have hsq : (1 + 2 * (δ x : ℝ))^2 ≤ (12 * (1 + (s x : ℝ)))^2 := by gcongr
    have hinner := hgrowth (centre x) (s x)
    change c * (1 + (s x : ℝ))^2 ≤ (inner x).card at hinner
    calc
      _ ≤ c * (12 * (1 + (s x : ℝ)))^2 := mul_le_mul_of_nonneg_left hsq hc.le
      _ = 144 * (c * (1 + (s x : ℝ))^2) := by ring
      _ ≤ _ := by gcongr
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm, Finset.mul_sum]
  change ∑ x ∈ F, c * (1 + 2 * (δ x : ℝ))^2 ≤ _
  calc
    _ ≤ ∑ x ∈ F, 144 * ((inner x).card : ℝ) := Finset.sum_le_sum hg
    _ = 144 * (∑ x ∈ F, (inner x).card : ℕ) := by simp [Finset.mul_sum]
    _ ≤ _ := by exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by norm_num)

/-- Packing on actual word balls under a quadratic lower bound at the identity. -/
theorem word_ball_packing [DecidableEq Q] (B : WordLength T) (hTfin : T.Finite)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (c : ℝ) (hc : 0 < c)
    (hgrowth : ∀ s : ℕ, c * (1 + (s : ℝ))^2 ≤ (wordBall hTfin 1 s).card)
    (h : Q) (R : ℕ) (hh : wordDistance B h 1 = 4 * R)
    (w : Wreath D Q)
    (F : Finset Q) (hF : ∀ x ∈ F, x ∈ wordBall hTfin h R ∧ config w x ≠ 1) :
    (∑ x ∈ F, (1 + 2 * (switchDistance (wordDistance B) x w : ℝ))^2) ≤
      144 * (wordBall hTfin h R).card / c :=
  lamp_ball_packing B hT (wordBall hTfin) (fun z x r => mem_wordBall B hTfin x z r)
    c hc (by intro x s; simpa using hgrowth s) h R hh w F hF

#print axioms word_ball_packing

#print axioms wordDistance_geodesic
#print axioms lamp_ball_packing

end KlisseQ35