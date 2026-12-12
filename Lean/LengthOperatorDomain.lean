import BinaryCommutator

open scoped ENNReal

namespace KlisseQ35

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- The maximal ℓ² domain of the word-length multiplication operator. -/
def lengthOperatorDomain {G : Type*} [Group G] {S : Set G}
    (L : WordLength S) (f : RegularL2 G) : Prop :=
  Memℓp (fun w => (L.length w : ℂ) * f w) 2

/-- Multiplication by word length on its maximal domain. -/
def lengthOperator {G : Type*} [Group G] {S : Set G} (L : WordLength S)
    (f : RegularL2 G) (hf : lengthOperatorDomain L f) : RegularL2 G :=
  ⟨fun w => (L.length w : ℂ) * f w, hf⟩

/-- A bounded operator implementing the commutator on the maximal domain. -/
def isLengthCommutator {G : Type*} [Group G] {S : Set G} (L : WordLength S)
    (A C : RegularL2 G →L[ℂ] RegularL2 G) : Prop :=
  ∀ (f : RegularL2 G) (hf : lengthOperatorDomain L f),
    ∃ hAf : lengthOperatorDomain L (A f),
      lengthOperator L (A f) hAf = C f + A (lengthOperator L f hf)

/-- Checking the bounded commutator on delta vectors also gives domain invariance
and the commutator identity on the maximal domain. -/
theorem isLengthCommutator_of_delta {G : Type*} [Group G] [DecidableEq G] {S : Set G}
    (L : WordLength S) (A C : RegularL2 G →L[ℂ] RegularL2 G)
    (entry : ∀ w v : G,
      C (lp.single (E := fun _ : G => ℂ) 2 v 1) w =
        (L.length w : ℂ) * A (lp.single (E := fun _ : G => ℂ) 2 v 1) w -
          A ((L.length v : ℂ) • lp.single (E := fun _ : G => ℂ) 2 v 1) w) :
    isLengthCommutator L A C := by
  classical
  intro f hf
  let Df := lengthOperator L f hf
  let δ (v : G) := lp.single (E := fun _ : G => ℂ) 2 v 1
  have hpoint (w : G) : (L.length w : ℂ) * A f w = (C f + A Df) w := by
    let e := lp.evalCLM (𝕜 := ℂ) (p := 2) (E := fun _ : G => ℂ) w
    let CA := e.comp C
    let AA := e.comp A
    have hf' := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) f
    have hd' := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) Df
    have h₁ := (AA.hasSum hf').mul_left (L.length w : ℂ)
    have h₂ := (CA.hasSum hf').add (AA.hasSum hd')
    rw [lp.coeFn_add]
    change (L.length w : ℂ) * AA f = CA f + AA Df
    apply HasSum.unique h₁
    apply h₂.congr_fun
    intro v
    have hsingle (z : ℂ) : lp.single (E := fun _ : G => ℂ) 2 v z = z • δ v := by
      ext x
      by_cases h : x = v <;> simp [δ, lp.coeFn_single, h]
    symm
    change C (lp.single 2 v (f v)) w + A (lp.single 2 v (Df v)) w =
      (L.length w : ℂ) * A (lp.single 2 v (f v)) w
    simp only [hsingle, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    change f v * C (δ v) w + ((L.length v : ℂ) * f v) * A (δ v) w =
      (L.length w : ℂ) * (f v * A (δ v) w)
    rw [entry w v, map_smul, lp.coeFn_smul]
    change f v * ((L.length w : ℂ) * A (δ v) w - (L.length v : ℂ) * A (δ v) w) +
      ((L.length v : ℂ) * f v) * A (δ v) w =
      (L.length w : ℂ) * (f v * A (δ v) w)
    ring
  have hAf : lengthOperatorDomain L (A f) := by
    unfold lengthOperatorDomain
    simpa only [hpoint] using lp.memℓp (C f + A Df)
  exact ⟨hAf, lp.ext (funext hpoint)⟩

#print axioms isLengthCommutator_of_delta

end KlisseQ35
