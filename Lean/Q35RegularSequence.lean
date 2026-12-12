import BinaryLampSign
import Q35Assembly

open scoped ENNReal BigOperators
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private abbrev W (Q : Type*) [Group Q] := Wreath BinaryLamp Q

/-- An actual sequence of operators in the regular representation, with
uniformly bounded word-length commutators and pairwise norm separation. -/
theorem binary_regular_disjoint_sequence {Q : Type*} [Group Q] [DecidableEq Q] [Infinite Q]
    [DecidableEq (W Q)] {S : Set (W Q)} {T : Set Q}
    (L : WordLength S) (B : WordLength T) (hS : S.Finite) (hTfin : T.Finite)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (c : ℝ) (hc : 0 < c)
    (growth : ∀ r : ℕ, c * (1 + (r : ℝ))^2 ≤ (wordBall hTfin 1 r).card) :
    ∃ U : ℕ → Finset Q, ∃ M : ℝ, 0 < M ∧
      (∀ i, (U i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i j, i ≠ j → 2 ≤ ‖regularSwitchAverage (U i) - regularSwitchAverage (U j)‖) ∧
      (∀ i, ∃ C : RegularL2 (W Q) →L[ℂ] RegularL2 (W Q), ‖C‖ ≤ M ∧
        ∀ w v : W Q,
          C (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w =
            (L.length w : ℂ) * regularSwitchAverage (U i)
              (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w -
            regularSwitchAverage (U i)
              ((L.length v : ℂ) • lp.single (E := fun _ : W Q => ℂ) 2 v 1) w) := by
  obtain ⟨b, hb, hjump⟩ := switch_length_jump L B hS hTfin hT
  obtain ⟨centres, hd, hdisj⟩ := exists_disjoint_radial_balls B hTfin hT
  let U := fun i : ℕ => wordBall hTfin (centres i) (4^i)
  let K := 144 * (b : ℝ)^2 / c
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu (i : ℕ) : (U i).Nonempty :=
    ⟨centres i, (mem_wordBall B hTfin (centres i) (centres i) (4^i)).mpr (by simp)⟩
  refine ⟨U, 1 + 2 * Real.sqrt K, by positivity, hu, fun i j hij => hdisj hij, ?_, ?_⟩
  · intro i j hij
    exact regularSwitchAverage_separated (U i) (U j) (hu i) (hu j) (hdisj hij)
  · intro i
    have row : ∀ w, creationRowSq L (U i) w ≤ K / (U i).card := by
      intro w
      have hh := (wordDistance_symm B hT (centres i) 1).trans (hd i)
      have hr := binary_creation_row_bound L B hTfin hT c hc growth b hjump
        (centres i) (4^i) hh w
      simpa [U, K, div_div] using hr
    obtain ⟨C, hnorm, hent⟩ := binaryCommutator_bounded L (U i) (hu i) K hK row
    exact ⟨C, hnorm.trans (by linarith), fun w v =>
      (hent w v).trans (binaryCommutatorEntry_regular L (U i) w v)⟩

theorem binary_regular_separated_sequence {Q : Type*} [Group Q] [DecidableEq Q] [Infinite Q]
    [DecidableEq (W Q)] {S : Set (W Q)} {T : Set Q}
    (L : WordLength S) (B : WordLength T) (hS : S.Finite) (hTfin : T.Finite)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (c : ℝ) (hc : 0 < c)
    (growth : ∀ r : ℕ, c * (1 + (r : ℝ))^2 ≤ (wordBall hTfin 1 r).card) :
    ∃ U : ℕ → Finset Q, ∃ M : ℝ, 0 < M ∧
      (∀ i j, i ≠ j → 2 ≤ ‖regularSwitchAverage (U i) - regularSwitchAverage (U j)‖) ∧
      (∀ i, ∃ C : RegularL2 (W Q) →L[ℂ] RegularL2 (W Q), ‖C‖ ≤ M ∧
        ∀ w v : W Q,
          C (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w =
            (L.length w : ℂ) * regularSwitchAverage (U i)
              (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w -
            regularSwitchAverage (U i)
              ((L.length v : ℂ) • lp.single (E := fun _ : W Q => ℂ) 2 v 1) w) := by
  obtain ⟨U, M, hM, _, _, hsep, hcomm⟩ :=
    binary_regular_disjoint_sequence L B hS hTfin hT c hc growth
  exact ⟨U, M, hM, hsep, hcomm⟩
#print axioms binary_regular_disjoint_sequence
end KlisseQ35