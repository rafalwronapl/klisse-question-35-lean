import ReducedVectorStates

open scoped ENNReal
set_option maxHeartbeats 1500000
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

noncomputable def reducedSwitchAverage {Q : Type*} [Group Q] [DecidableEq Q] (U : Finset Q) :
    reducedRegularAlgebra (Wreath BinaryLamp Q) :=
  ⟨regularSwitchAverage U, regularSwitchAverage_mem_reduced U⟩

theorem reducedSwitchAverage_state_separation {Q : Type*} [Group Q] [DecidableEq Q]
    (U V : Finset Q) (hU : U.Nonempty) (hV : V.Nonempty) (hd : Disjoint U V) :
    ∃ φ ∈ weakStarStates (1 : reducedRegularAlgebra (Wreath BinaryLamp Q)) (fun a => star a * a),
      φ (reducedSwitchAverage U) - φ (reducedSwitchAverage V) = -2 := by
  obtain ⟨v, hv, he⟩ := regularSwitchAverage_difference_eigen U V hU hV hd
  obtain ⟨φ, hφ, hval⟩ := subalgebra_state_of_eigen
    (reducedRegularAlgebra (Wreath BinaryLamp Q))
    (reducedSwitchAverage U - reducedSwitchAverage V) v hv (-2) he
  exact ⟨φ, hφ, by simpa only [map_sub] using hval⟩

#print axioms reducedSwitchAverage_state_separation
end KlisseQ35
