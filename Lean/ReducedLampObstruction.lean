import ReducedLampAnchor
import SeparatedEvaluations

open scoped ENNReal BoundedContinuousFunction
set_option maxHeartbeats 1500000
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev LampStates (Q : Type*) [Group Q] :=
  ↥(weakStarStates (1 : reducedRegularAlgebra (Wreath BinaryLamp Q)) (fun a => star a * a))

/-- The state-space obstruction, using the actual reduced lamp averages.
The Lipschitz bound is the one supplied by the commutator metric. -/
theorem reducedLampStates_not_compact {Q : Type*} [Group Q] [DecidableEq Q]
    [MetricSpace (LampStates Q)] (U : ℕ → Finset Q)
    (hu : ∀ i, (U i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (M : ℝ) (hM : 0 < M)
    (lip : ∀ i (x y : LampStates Q),
      dist ((x.val (reducedSwitchAverage (U i))).re / M)
        ((y.val (reducedSwitchAverage (U i))).re / M) ≤ dist x y) :
    ¬ @IsCompact (LampStates Q)
      (inferInstance : MetricSpace (LampStates Q)).toUniformSpace.toTopologicalSpace Set.univ := by
  intro hc
  letI : TopologicalSpace (LampStates Q) := (inferInstance : MetricSpace (LampStates Q)).toUniformSpace.toTopologicalSpace
  letI : CompactSpace (LampStates Q) := ⟨hc⟩
  let eval (i : ℕ) (x : LampStates Q) : ℝ := (x.val (reducedSwitchAverage (U i))).re / M
  have he (i : ℕ) : LipschitzWith 1 (eval i) := LipschitzWith.mk_one (lip i)
  let F (i : ℕ) : LampStates Q →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨eval i, (he i).continuous⟩
  obtain ⟨ψ, hψ, hz⟩ := reducedSwitchAverage_common_zero_state (Q := Q)
  let x₀ : LampStates Q := ⟨ψ, hψ⟩
  refine separatedEvaluations_not_compact x₀ F (2 / M) (by positivity)
    (fun i => ?_) (fun i => he i) (fun i j hij => ?_) hc
  · change (ψ (reducedSwitchAverage (U i))).re / M = 0
    simp [hz]
  · obtain ⟨φ, hφ, hval⟩ := reducedSwitchAverage_state_separation
      (U i) (U j) (hu i) (hu j) (hd i j hij)
    refine ⟨⟨φ, hφ⟩, ?_⟩
    change 2 / M ≤ dist ((φ (reducedSwitchAverage (U i))).re / M)
      ((φ (reducedSwitchAverage (U j))).re / M)
    have hreal := congrArg Complex.re hval
    change (φ (reducedSwitchAverage (U i))).re - (φ (reducedSwitchAverage (U j))).re = -2 at hreal
    rw [Real.dist_eq, ← sub_div, hreal, abs_div, abs_of_pos hM]
    norm_num

#print axioms reducedLampStates_not_compact
end KlisseQ35
