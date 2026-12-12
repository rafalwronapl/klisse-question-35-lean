import Q35ConnesMetric
import FreeGrowth

namespace KlisseQ35

/-- Question 3.5 for a base with a specified embedded rank-two free group.
The geometric theorem providing the embedding for every non-elementary
word-hyperbolic group is an external input. -/
theorem klisseQ35_of_free_embedding {Q : Type*} [Group Q] [DecidableEq Q] [Infinite Q]
    [DecidableEq (Wreath BinaryLamp Q)] {S : Set (Wreath BinaryLamp Q)} {T : Set Q}
    (hS : S.Finite) (hSsym : ∀ a ∈ S, a⁻¹ ∈ S) (hSgen : Subgroup.closure S = ⊤)
    (hT : T.Finite) (hTsym : ∀ a ∈ T, a⁻¹ ∈ T) (hTgen : Subgroup.closure T = ⊤)
    (e : FreeGroup Bool →* Q) (he : Function.Injective e) :
    (connesPseudoEMetricSpace (WordLength.ofSymmetricGenerators hSsym hSgen)).toUniformSpace.toTopologicalSpace ≠
      (inferInstance : TopologicalSpace (LampStates Q)) := by
  let B := WordLength.ofSymmetricGenerators hTsym hTgen
  obtain ⟨c, hc, growth⟩ := wordBall_quadratic_of_free_embedding B hT e he
  exact binaryConnes_topology_ne_weakStar_of_quadratic_growth _ B hS hT hTsym c hc growth

#print axioms klisseQ35_of_free_embedding

end KlisseQ35
