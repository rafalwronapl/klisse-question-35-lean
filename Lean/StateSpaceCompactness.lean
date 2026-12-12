import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

open Set
open scoped BoundedContinuousFunction
namespace KlisseQ35

/-- On a compact metric state space, evaluations that are anchored at
one state and uniformly 1-Lipschitz form a totally bounded family. -/
theorem anchoredLipschitz_totallyBounded {X : Type*} [MetricSpace X] [CompactSpace X]
    (x₀ : X) (A : Set (X →ᵇ ℝ))
    (anchor : ∀ f ∈ A, f x₀ = 0)
    (lip : ∀ f ∈ A, LipschitzWith 1 f) : TotallyBounded A := by
  obtain ⟨R, hR⟩ := (isCompact_univ.isBounded : Bornology.IsBounded (Set.univ : Set X)).subset_closedBall x₀
  have equi : Equicontinuous ((↑) : A → X → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro x y hxy f
    have hh := (lip f.val f.property).dist_le_mul x y
    simpa using hh.trans_lt (by simpa using hxy)
  have hc := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) R)
    (isCompact_closedBall _ _) A (fun f x hf => by
      have hh := (lip f hf).dist_le_mul x x₀
      rw [anchor f hf] at hh
      exact Metric.mem_closedBall.mpr ((by simpa using hh : dist (f x) 0 ≤ dist x x₀).trans
        (Metric.mem_closedBall.mp (hR (mem_univ x))))) equi
  exact hc.totallyBounded.subset subset_closure

/-- The state-space formulation of the total-boundedness implication.
The norming evaluation map is isolated from the compactness argument. -/
theorem evaluation_totallyBounded {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    (x₀ : X) (A : Set Y) (eval : Y → X →ᵇ ℝ) (he : Isometry eval)
    (anchor : ∀ a ∈ A, eval a x₀ = 0)
    (lip : ∀ a ∈ A, LipschitzWith 1 (eval a)) : TotallyBounded A := by
  have hb : TotallyBounded (eval '' A) := anchoredLipschitz_totallyBounded x₀ _ (by
    rintro f ⟨a, ha, rfl⟩
    exact anchor a ha) (by
    rintro f ⟨a, ha, rfl⟩
    exact lip a ha)
  exact (totallyBounded_image_iff he.isUniformInducing).mp hb

#print axioms evaluation_totallyBounded
end KlisseQ35