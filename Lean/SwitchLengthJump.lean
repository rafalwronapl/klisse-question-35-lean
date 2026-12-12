import WreathWordLength
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace KlisseQ35

variable {D Q : Type*} [Group D] [Group Q]
variable {S : Set (Wreath D Q)} {T : Set Q}

def wordDistance (B : WordLength T) (x y : Q) : ℕ := B.length (x⁻¹ * y)

theorem wordDistance_symm (B : WordLength T) (hT : ∀ a ∈ T, a⁻¹ ∈ T) (x y : Q) :
    wordDistance B x y = wordDistance B y x := by
  simpa [wordDistance] using (B.inv_length hT (x⁻¹ * y)).symm

theorem wordDistance_triangle (B : WordLength T) (x y z : Q) :
    wordDistance B x z ≤ wordDistance B x y + wordDistance B y z := by
  have he : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by group
  simpa only [he, wordDistance] using B.mul_le (x⁻¹ * y) (y⁻¹ * z)

@[simp] theorem wordDistance_self (B : WordLength T) (x : Q) :
    wordDistance B x x = 0 := by simp [wordDistance]

private theorem lift_length (L : WordLength S) (B : WordLength T) (u : ℕ)
    (hu : ∀ a ∈ T, L.length (cursorOnly a) ≤ u) (x : Q) :
    L.length (cursorOnly x) ≤ u * B.length x := by
  have liftWord (w : List Q) (hmem : ∀ a ∈ w, a ∈ T) :
      L.length (cursorOnly w.prod) ≤ u * w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha := hu a (hmem a (by simp))
      have ht := ih (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
      rw [List.prod_cons, cursorOnly_mul, List.length_cons, Nat.mul_succ]
      exact (L.mul_le _ _).trans (by omega)
  obtain ⟨w, hw, hmem, hlen⟩ := B.shortest x
  simpa only [hw, hlen] using liftWord w hmem

private theorem local_switch_length (L : WordLength S) (B : WordLength T)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (u v : ℕ)
    (hu : ∀ a ∈ T, L.length (cursorOnly a) ≤ u)
    (hv : ∀ a : D, L.length (lampSwitch 1 a) ≤ v) (x : Q) (a : D) :
    L.length (lampSwitch x a) ≤ 2 * u * B.length x + v := by
  rw [switch_via_cursor]
  have h₁ := lift_length L B u hu x
  have h₂ := lift_length L B u hu x⁻¹
  rw [B.inv_length hT] at h₂
  have h₃ := L.mul_le (cursorOnly x * lampSwitch 1 a) (cursorOnly x⁻¹)
  have h₄ := L.mul_le (cursorOnly x) (lampSwitch 1 a)
  have h₅ := hv a
  rw [Nat.mul_assoc, Nat.two_mul]
  omega

private theorem prefix_near (B : WordLength T) (hT : ∀ a ∈ T, a⁻¹ ∈ T)
    (r : ℕ)
    (hr : ∀ s ∈ S, ∀ z, config s z ≠ 1 → B.length z ≤ r)
    (word : List (Wreath D Q)) (hWord : ∀ s ∈ word, s ∈ S) (x : Q) :
    ∃ p t : List (Wreath D Q), word = p ++ t ∧
      wordDistance B (cursor p.prod) x ≤ switchDistance (wordDistance B) x word.prod + r := by
  obtain ⟨y, hy, hd⟩ := switchDistance_attained (wordDistance B) x word.prod
  have eat (p t : List (Wreath D Q))
      (hsplit : word = p ++ t) (hclose : wordDistance B (cursor p.prod) y ≤ r) :
      ∃ p t : List (Wreath D Q), word = p ++ t ∧
        wordDistance B (cursor p.prod) x ≤ switchDistance (wordDistance B) x word.prod + r := by
    refine ⟨p, t, hsplit, (wordDistance_triangle B _ y x).trans ?_⟩
    rw [wordDistance_symm B hT y x, hd]
    omega
  rcases hy with he | hc | ⟨_, hl⟩
  · subst y
    exact eat [] word (by simp) (by simp)
  · subst y
    exact eat word [] (by simp) (by simp)
  · obtain ⟨p, g, t, hsplit, hcontrib⟩ := exists_generator_touch word y hl
    have hg : g ∈ S := hWord g (by rw [hsplit]; simp)
    exact eat p (g :: t) hsplit (hr g hg _ hcontrib)

private theorem switch_length_one_way (L : WordLength S) (B : WordLength T)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (r u v : ℕ)
    (hr : ∀ s ∈ S, ∀ z, config s z ≠ 1 → B.length z ≤ r)
    (hu : ∀ a ∈ T, L.length (cursorOnly a) ≤ u)
    (hv : ∀ a : D, L.length (lampSwitch 1 a) ≤ v)
    (x : Q) (w : Wreath D Q) (a : D) :
    L.length (lampSwitch x a * w) ≤
      L.length w + 2 * u * (switchDistance (wordDistance B) x w + r) + v := by
  obtain ⟨word, hprod, hword, hlen⟩ := L.shortest w
  obtain ⟨p, t, hsplit, hclose⟩ := prefix_near B hT r hr word hword x
  rw [hprod] at hclose
  have hmemP : ∀ z ∈ p, z ∈ S := fun z hz => hword z (by rw [hsplit]; exact List.mem_append_left _ hz)
  have hmemT : ∀ z ∈ t, z ∈ S := fun z hz => hword z (by rw [hsplit]; exact List.mem_append_right _ hz)
  have hlenP := L.le_word p hmemP
  have hlenT := L.le_word t hmemT
  rw [hsplit, List.length_append] at hlen
  have hprod' : p.prod * t.prod = w := by simpa [hsplit] using hprod
  let k := p.prod⁻¹ * lampSwitch x a * p.prod
  have hk : L.length k ≤ 2 * u * (switchDistance (wordDistance B) x w + r) + v := by
    dsimp [k]
    rw [conjugate_switch]
    exact (local_switch_length L B hT u v hu hv _ _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hclose) _)
  have hinsert : p.prod * k * t.prod = lampSwitch x a * w := by
    rw [← hprod']
    dsimp [k]
    group
  rw [← hinsert]
  have hbound₁ := L.mul_le (p.prod * k) t.prod
  have hbound₂ := L.mul_le p.prod k
  omega

/-- Two-sided jump estimate in the word length of an arbitrary generating set.
The three bounds are on generator support, base lifts and identity-site switches. -/
theorem switch_length_jump_of_bounds (L : WordLength S) (B : WordLength T)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (r u v : ℕ)
    (hr : ∀ s ∈ S, ∀ z, config s z ≠ 1 → B.length z ≤ r)
    (hu : ∀ a ∈ T, L.length (cursorOnly a) ≤ u)
    (hv : ∀ a : D, L.length (lampSwitch 1 a) ≤ v) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (x : Q) (w : Wreath D Q) (a : D),
      |(L.length (lampSwitch x a * w) : ℤ) - (L.length w : ℤ)| ≤
        (b : ℤ) * (1 + (switchDistance (wordDistance B) x w : ℤ)) := by
  refine ⟨2 * u * (1 + r) + v + 1, by omega, ?_⟩
  intro x w a
  have hf := switch_length_one_way L B hT r u v hr hu hv x w a
  have hb := switch_length_one_way L B hT r u v hr hu hv x (lampSwitch x a * w) a⁻¹
  rw [← mul_assoc, switch_inverse, one_mul, switchDistance_switch] at hb
  have hcoef : 2 * (u : ℤ) * ((switchDistance (wordDistance B) x w : ℤ) + (r : ℤ)) + (v : ℤ) ≤
      (2 * (u : ℤ) * (1 + (r : ℤ)) + (v : ℤ) + 1) *
        (1 + (switchDistance (wordDistance B) x w : ℤ)) := by
    have hnon : 0 ≤ (2 * (u : ℤ) * (r : ℤ) + (v : ℤ) + 1) *
        (switchDistance (wordDistance B) x w : ℤ) := by positivity
    have hu0 : 0 ≤ (u : ℤ) := by positivity
    nlinarith only [hnon, hu0]
  have hf' : (L.length (lampSwitch x a * w) : ℤ) ≤
      (L.length w : ℤ) + 2 * (u : ℤ) * ((switchDistance (wordDistance B) x w : ℤ) + (r : ℤ)) + (v : ℤ) := by
    exact_mod_cast hf
  have hb' : (L.length w : ℤ) ≤
      (L.length (lampSwitch x a * w) : ℤ) + 2 * (u : ℤ) * ((switchDistance (wordDistance B) x w : ℤ) + (r : ℤ)) + (v : ℤ) := by
    exact_mod_cast hb
  push_cast
  apply abs_le.mpr
  constructor <;> omega

/-- Uniform two-sided length jumps for a finite lamp group and any finite
generating sets of the base and of the restricted wreath product. -/
theorem switch_length_jump [Finite D] (L : WordLength S) (B : WordLength T)
    (hS : S.Finite) (hTfin : T.Finite) (hT : ∀ a ∈ T, a⁻¹ ∈ T) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (x : Q) (w : Wreath D Q) (a : D),
      |(L.length (lampSwitch x a * w) : ℤ) - (L.length w : ℤ)| ≤
        (b : ℤ) * (1 + (switchDistance (wordDistance B) x w : ℤ)) := by
  classical
  letI : Fintype D := Fintype.ofFinite D
  let support (w : Wreath D Q) := (show (Function.mulSupport (config w)).Finite from w.property).toFinset
  let r := hS.toFinset.sup (fun w => (support w).sup B.length)
  let u := hTfin.toFinset.sup (fun z => L.length (cursorOnly z))
  let v := Finset.univ.sup (fun a : D => L.length (lampSwitch 1 a))
  apply switch_length_jump_of_bounds L B hT r u v
  · intro w hw z hz
    refine le_trans (Finset.le_sup (s := support w) (f := B.length) ?_) ?_
    · exact ((show (Function.mulSupport (config w)).Finite from w.property).mem_toFinset).mpr hz
    · exact Finset.le_sup (s := hS.toFinset) (f := fun t => (support t).sup B.length) (hS.mem_toFinset.mpr hw)
  · intro a ha
    exact Finset.le_sup (s := hTfin.toFinset) (f := fun z => L.length (cursorOnly z)) (hTfin.mem_toFinset.mpr ha)
  · intro a
    exact Finset.le_sup (f := fun a : D => L.length (lampSwitch 1 a)) (Finset.mem_univ _)

#print axioms switch_length_jump

#print axioms switch_length_jump_of_bounds

end KlisseQ35