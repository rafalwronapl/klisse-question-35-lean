import ReducedLampStates

open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 1500000
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem reducedSwitchAverage_common_zero_state {Q : Type*} [Group Q] [DecidableEq Q] :
    ∃ φ ∈ weakStarStates (1 : reducedRegularAlgebra (Wreath BinaryLamp Q)) (fun a => star a * a),
      ∀ U : Finset Q, φ (reducedSwitchAverage U) = 0 := by
  classical
  let G := Wreath BinaryLamp Q
  let δ : RegularL2 G := lp.single (E := fun _ : G => ℂ) 2 1 1
  have hn : ‖δ‖ = 1 := by simp [δ, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  obtain ⟨ψ, hψ, hrestrict⟩ := restrictOperatorState (reducedRegularAlgebra G)
    (vectorFunctional δ).toWeakDual (vectorFunctional_isState δ hn)
  refine ⟨ψ, hψ, fun U => ?_⟩
  rw [hrestrict]
  change ⟪δ, regularSwitchAverage U δ⟫_ℂ = 0
  rw [show δ = lp.single (E := fun _ : G => ℂ) 2 1 1 from rfl, lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, mul_one]
  unfold regularSwitchAverage
  rw [regularFiniteSum_apply]
  apply Finset.sum_eq_zero
  intro x _
  have hx : (lampSwitch x binarySwitch : G) ≠ 1 := by
    intro he
    have hh := congrArg (fun w : G => config w x) he
    simpa [binarySwitch] using hh
  simp [lp.coeFn_single, Pi.single_apply, hx]

#print axioms reducedSwitchAverage_common_zero_state
end KlisseQ35
