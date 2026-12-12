import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.Group

namespace KlisseQ35

/-- Finitely supported configurations inside the regular wreath product. -/
def restrictedWreath (D Q : Type*) [Group D] [Group Q] : Subgroup (D ≀ᵣ Q) where
  carrier := {w | (Function.mulSupport w.left).Finite}
  one_mem' := by
    change (Function.mulSupport (1 : Q → D)).Finite
    simp
  mul_mem' := by
    intro a b ha hb
    let move : Q → Q := fun x => a.right⁻¹ * x
    have hi : Function.Injective move := fun _ _ h => mul_left_cancel h
    have ha' : (Function.mulSupport a.left).Finite := ha
    have hb' : (move ⁻¹' Function.mulSupport b.left).Finite :=
      Set.Finite.preimage hi.injOn hb
    refine (ha'.union hb').subset ?_
    intro x hx
    by_contra hn
    have h₁ : a.left x = 1 := by
      by_contra h
      exact hn (Or.inl h)
    have h₂ : b.left (move x) = 1 := by
      by_contra h
      exact hn (Or.inr h)
    exact hx (show a.left x * b.left (move x) = 1 by rw [h₁, h₂, mul_one])
  inv_mem' := by
    intro a ha
    let move : Q → Q := fun x => a.right * x
    have hi : Function.Injective move := fun _ _ h => mul_left_cancel h
    refine (Set.Finite.preimage hi.injOn ha).subset ?_
    intro x hx h
    exact hx (show (a.left (move x))⁻¹ = 1 by rw [h, inv_one])

abbrev Wreath (D Q : Type*) [Group D] [Group Q] := ↥(restrictedWreath D Q)

variable {D Q : Type*} [Group D] [Group Q]

def config (w : Wreath D Q) : Q → D := w.val.left
def cursor (w : Wreath D Q) : Q := w.val.right

@[simp] theorem config_one (x : Q) : config (1 : Wreath D Q) x = 1 := rfl
@[simp] theorem cursor_one : cursor (1 : Wreath D Q) = 1 := rfl

theorem config_mul (a b : Wreath D Q) (x : Q) :
    config (a * b) x = config a x * config b ((cursor a)⁻¹ * x) := rfl

@[simp] theorem cursor_mul (a b : Wreath D Q) :
    cursor (a * b) = cursor a * cursor b := rfl

def cursorOnly (q : Q) : Wreath D Q :=
  ⟨RegularWreathProduct.inl q, by
    change (Function.mulSupport (1 : Q → D)).Finite
    simp⟩

@[simp] theorem cursorOnly_one : cursorOnly (D := D) (1 : Q) = 1 := rfl

@[simp] theorem cursorOnly_mul (a b : Q) :
    cursorOnly (D := D) (a * b) = cursorOnly a * cursorOnly b :=
  Subtype.ext (map_mul RegularWreathProduct.inl a b)

noncomputable def lampSwitch (x : Q) (color : D) : Wreath D Q := by
  classical
  refine ⟨⟨fun y => if y = x then color else 1, 1⟩, ?_⟩
  apply (Set.finite_singleton x).subset
  intro y hy
  by_contra h
  exact hy (if_neg h)

@[simp] theorem switchConfig (x y : Q) (color : D) (h : y ≠ x) :
    config (lampSwitch x color) y = 1 := by
  classical
  simp [config, lampSwitch, h]

@[simp] theorem switchConfig_same (x : Q) (color : D) :
    config (lampSwitch x color) x = color := by
  classical simp [config, lampSwitch]

@[simp] theorem switchCursor (x : Q) (color : D) :
    cursor (lampSwitch x color) = 1 := rfl

@[simp] theorem switch_config_other (w : Wreath D Q) (x y : Q) (a : D) (h : y ≠ x) :
    config (lampSwitch x a * w) y = config w y := by
  rw [config_mul]
  simp [h]

theorem switch_inverse (x : Q) (a : D) :
    lampSwitch x a⁻¹ * lampSwitch x a = 1 := by
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · funext y
    change config (lampSwitch x a⁻¹ * lampSwitch x a) y = 1
    rw [config_mul]
    simp only [switchCursor, inv_one, one_mul]
    by_cases h : y = x
    · subst y
      simp
    · simp [h]
  · change (1 : Q) * 1 = 1
    simp

theorem conjugate_switch (p : Wreath D Q) (x : Q) (a : D) :
    p⁻¹ * lampSwitch x a * p =
      lampSwitch ((cursor p)⁻¹ * x) ((config p x)⁻¹ * a * config p x) := by
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · funext y
    change config (p⁻¹ * lampSwitch x a * p) y =
      config (lampSwitch ((cursor p)⁻¹ * x) ((config p x)⁻¹ * a * config p x)) y
    have hinv : config p⁻¹ y = (config p (cursor p * y))⁻¹ := rfl
    have hcur : cursor p⁻¹ = (cursor p)⁻¹ := rfl
    rw [config_mul, config_mul, hinv, cursor_mul, switchCursor, mul_one, hcur, inv_inv]
    by_cases h : cursor p * y = x
    · have hy : y = (cursor p)⁻¹ * x := by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [h, switchConfig_same, hy, switchConfig_same]
    · have hy : y ≠ (cursor p)⁻¹ * x := by
        intro he
        apply h
        rw [he, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [switchConfig _ _ _ h, switchConfig _ _ _ hy, mul_one, inv_mul_cancel]
  · change cursor (p⁻¹ * lampSwitch x a * p) = cursor (lampSwitch _ _)
    have hcur : cursor p⁻¹ = (cursor p)⁻¹ := rfl
    simp [hcur]

theorem switch_via_cursor (x : Q) (a : D) :
    lampSwitch x a = cursorOnly x * lampSwitch 1 a * cursorOnly x⁻¹ := by
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · funext y
    change config (lampSwitch x a) y = config (cursorOnly x * lampSwitch 1 a * cursorOnly x⁻¹) y
    simp only [config_mul, show ∀ z t : Q, config (cursorOnly (D := D) z) t = 1 from fun _ _ => rfl,
      show ∀ z : Q, cursor (cursorOnly (D := D) z) = z from fun _ => rfl, one_mul, mul_one]
    by_cases h : y = x
    · rw [h, inv_mul_cancel, switchConfig_same, switchConfig_same]
    · have hh : x⁻¹ * y ≠ 1 := by
        intro he
        apply h
        calc
          y = x * (x⁻¹ * y) := by simp [← mul_assoc]
          _ = x := by simp [he]
      rw [switchConfig _ _ _ h, switchConfig _ _ _ hh]
  · change (1 : Q) = x * 1 * x⁻¹
    simp

/-- The length of a shortest list in the prescribed generating set. -/
structure WordLength {G : Type*} [Group G] (S : Set G) where
  length : G → ℕ
  shortest : ∀ g, ∃ word : List G, word.prod = g ∧
    (∀ a ∈ word, a ∈ S) ∧ word.length = length g
  le_word : ∀ word : List G, (∀ a ∈ word, a ∈ S) → length word.prod ≤ word.length

namespace WordLength
variable {G : Type*} [Group G] {S : Set G} (L : WordLength S)

/-- Every set which generates by finite positive words supplies a shortest word length. -/
noncomputable def ofGenerating (h : ∀ g : G, ∃ word : List G,
    word.prod = g ∧ (∀ a ∈ word, a ∈ S)) : WordLength S := by
  classical
  let existsLength (g : G) : ∃ n : ℕ, ∃ word : List G,
      word.prod = g ∧ (∀ a ∈ word, a ∈ S) ∧ word.length = n := by
    obtain ⟨word, hg, hS⟩ := h g
    exact ⟨word.length, word, hg, hS, rfl⟩
  exact ⟨fun g => Nat.find (existsLength g), fun g => Nat.find_spec (existsLength g),
    fun word hS => Nat.find_min' (existsLength word.prod) ⟨word, rfl, hS, rfl⟩⟩

private theorem inverseWord_prod (v : List G) : (v.reverse.map Inv.inv).prod = v.prod⁻¹ := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih]
    simp

/-- A symmetric set with full subgroup closure generates by positive words. -/
noncomputable def ofSymmetricGenerators (hS : ∀ a ∈ S, a⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) : WordLength S := by
  apply ofGenerating
  intro g
  have hg : g ∈ Subgroup.closure S := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact ⟨[a], by simp, by simpa⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨wa, hpa, hwa⟩ := ha
    obtain ⟨wb, hpb, hwb⟩ := hb
    refine ⟨wa ++ wb, by simp [hpa, hpb], ?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hwa x) (hwb x)
  | inv a _ ha =>
    obtain ⟨word, hprod, hword⟩ := ha
    refine ⟨word.reverse.map Inv.inv, by rw [inverseWord_prod, hprod], ?_⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact hS z (hword z (List.mem_reverse.mp hz))

theorem mul_le (a b : G) : L.length (a * b) ≤ L.length a + L.length b := by
  obtain ⟨wa, ha, hwa, hla⟩ := L.shortest a
  obtain ⟨wb, hb, hwb, hlb⟩ := L.shortest b
  have h := L.le_word (wa ++ wb) (by
    simp only [List.mem_append]
    exact fun x hx => hx.elim (hwa x) (hwb x))
  simpa [ha, hb, hla, hlb] using h

@[simp] theorem one_length : L.length 1 = 0 := by
  exact Nat.eq_zero_of_le_zero (L.le_word [] (by simp))

theorem inv_length (hS : ∀ a ∈ S, a⁻¹ ∈ S) (a : G) :
    L.length a⁻¹ = L.length a := by
  have oneWay (g : G) : L.length g⁻¹ ≤ L.length g := by
    obtain ⟨w, hw, hmem, hlen⟩ := L.shortest g
    have h := L.le_word (w.reverse.map Inv.inv) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact hS z (hmem z (List.mem_reverse.mp hz)))
    rw [inverseWord_prod, hw, List.length_map, List.length_reverse, hlen] at h
    exact h
  exact le_antisymm (oneWay a) (by simpa using oneWay a⁻¹)

end WordLength

/-- A nontrivial final lamp has a contributing generator after some prefix. -/
theorem exists_generator_touch (word : List (Wreath D Q)) (y : Q)
    (hy : config word.prod y ≠ 1) :
    ∃ pre s suffix, word = pre ++ s :: suffix ∧
      config s ((cursor pre.prod)⁻¹ * y) ≠ 1 := by
  induction word generalizing y with
  | nil => exact False.elim (hy (by simp))
  | cons a word ih =>
    by_cases ha : config a y = 1
    · have htail : config word.prod ((cursor a)⁻¹ * y) ≠ 1 := by
        simpa [List.prod_cons, config_mul, ha] using hy
      obtain ⟨p, s, t, hp, hn⟩ := ih _ htail
      exact ⟨a :: p, s, t, by simp [hp], by simpa [mul_assoc] using hn⟩
    · exact ⟨[], a, word, rfl, by simpa using ha⟩

/-- Endpoints and the lit lamps distinct from the switched site. -/
def eligible (x : Q) (w : Wreath D Q) (y : Q) : Prop :=
  y = 1 ∨ y = cursor w ∨ (y ≠ x ∧ config w y ≠ 1)

theorem eligible_switch (x y : Q) (a : D) (w : Wreath D Q) :
    eligible x (lampSwitch x a * w) y ↔ eligible x w y := by
  by_cases h : y = x
  · simp [eligible, h]
  · simp [eligible, h]

/-- Shortest base distance from a site to the eligible set, which always contains the identity. -/
noncomputable def switchDistance (d : Q → Q → ℕ) (x : Q) (w : Wreath D Q) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ y, eligible x w y ∧ d x y = n from
    ⟨d x 1, 1, Or.inl rfl, rfl⟩)

theorem switchDistance_min (d : Q → Q → ℕ) (x y : Q) (w : Wreath D Q)
    (hy : eligible x w y) : switchDistance d x w ≤ d x y := by
  classical
  unfold switchDistance
  exact Nat.find_min' _ ⟨y, hy, rfl⟩

theorem switchDistance_attained (d : Q → Q → ℕ) (x : Q) (w : Wreath D Q) :
    ∃ y, eligible x w y ∧ d x y = switchDistance d x w := by
  classical
  unfold switchDistance
  exact Nat.find_spec (show ∃ n : ℕ, ∃ y : Q, eligible x w y ∧ d x y = n from
    ⟨d x 1, 1, Or.inl rfl, rfl⟩)

theorem switchDistance_switch (d : Q → Q → ℕ) (x : Q) (w : Wreath D Q) (a : D) :
    switchDistance d x (lampSwitch x a * w) = switchDistance d x w := by
  obtain ⟨y, hy, hdy⟩ := switchDistance_attained d x w
  obtain ⟨z, hz, hdz⟩ := switchDistance_attained d x (lampSwitch x a * w)
  exact le_antisymm (hdy ▸ switchDistance_min d x y _ ((eligible_switch x y a w).mpr hy))
    (hdz ▸ switchDistance_min d x z _ ((eligible_switch x z a w).mp hz))

#print axioms restrictedWreath
#print axioms WordLength.ofGenerating
#print axioms exists_generator_touch
#print axioms switchDistance_switch

end KlisseQ35