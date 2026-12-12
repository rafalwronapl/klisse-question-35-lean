import ReducedLampObstruction
import Q35RegularSequence
import RegularSelfAdjoint

open scoped ENNReal
set_option maxHeartbeats 1500000
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private abbrev W (Q : Type*) [Group Q] := Wreath BinaryLamp Q

/-- The state-space conclusion from quadratic growth and the defining test
inequality for averages with bounded word-length commutators. -/
theorem binaryRegularMetric_not_compact {Q : Type*} [Group Q] [DecidableEq Q] [Infinite Q]
    [DecidableEq (W Q)] [MetricSpace (LampStates Q)] {S : Set (W Q)} {T : Set Q}
    (L : WordLength S) (B : WordLength T) (hS : S.Finite) (hTfin : T.Finite)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (c : ℝ) (hc : 0 < c)
    (growth : ∀ r : ℕ, c * (1 + (r : ℝ))^2 ≤ (wordBall hTfin 1 r).card)
    (test : ∀ (U : Finset Q) (M : ℝ), 0 < M → IsSelfAdjoint (regularSwitchAverage U) →
      ∀ C : RegularL2 (W Q) →L[ℂ] RegularL2 (W Q), ‖C‖ ≤ M →
      (∀ w v : W Q,
        C (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w =
          (L.length w : ℂ) * regularSwitchAverage U
            (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w -
          regularSwitchAverage U
            ((L.length v : ℂ) • lp.single (E := fun _ : W Q => ℂ) 2 v 1) w) →
      ∀ x y : LampStates Q,
        dist ((x.val (reducedSwitchAverage U)).re / M)
          ((y.val (reducedSwitchAverage U)).re / M) ≤ dist x y) :
    ¬ @IsCompact (LampStates Q)
      (inferInstance : MetricSpace (LampStates Q)).toUniformSpace.toTopologicalSpace Set.univ := by
  obtain ⟨U, M, hM, hu, hd, _, hcomm⟩ :=
    binary_regular_disjoint_sequence L B hS hTfin hT c hc growth
  apply reducedLampStates_not_compact U hu hd M hM
  intro i x y
  obtain ⟨C, hC, hentry⟩ := hcomm i
  exact test (U i) M hM (regularSwitchAverage_selfAdjoint _) C hC hentry x y

#print axioms binaryRegularMetric_not_compact

/-- A noncompact candidate metric cannot induce the weak-star topology. -/
theorem lampMetric_topology_ne_weakStar {Q : Type*} [Group Q]
    (m : MetricSpace (LampStates Q))
    (h : ¬ @IsCompact (LampStates Q) m.toUniformSpace.toTopologicalSpace Set.univ) :
    m.toUniformSpace.toTopologicalSpace ≠ (inferInstance : TopologicalSpace (LampStates Q)) := by
  intro he
  apply h
  rw [he]
  letI : CompactSpace (LampStates Q) :=
    isCompact_iff_compactSpace.mp (reducedRegularStates_isCompact (Wreath BinaryLamp Q))
  exact isCompact_univ

#print axioms lampMetric_topology_ne_weakStar
end KlisseQ35
