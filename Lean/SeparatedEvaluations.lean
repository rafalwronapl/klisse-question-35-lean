import StateSpaceCompactness
import Mathlib.Topology.MetricSpace.Cauchy

open Set Filter
open scoped BoundedContinuousFunction
namespace KlisseQ35

/-- Pairwise separation at possibly different test states rules out a
compact metric carrying a uniformly Lipschitz family of evaluations. -/
theorem separatedEvaluations_not_compact {X : Type*} [MetricSpace X]
    (x₀ : X) (F : ℕ → X →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε)
    (anchor : ∀ i, F i x₀ = 0)
    (lip : ∀ i, LipschitzWith 1 (F i))
    (sep : ∀ i j, i ≠ j → ∃ x, ε ≤ dist (F i x) (F j x)) :
    ¬ IsCompact (Set.univ : Set X) := by
  intro hc
  letI : CompactSpace X := ⟨hc⟩
  have ht : TotallyBounded (range F) :=
    anchoredLipschitz_totallyBounded x₀ (range F)
      (by rintro _ ⟨i, rfl⟩; exact anchor i)
      (by rintro _ ⟨i, rfl⟩; exact lip i)
  have hcl := ht.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨f, _, φ, hφ, hf⟩ := hcl.isSeqCompact
    (fun n => subset_closure (mem_range_self n) : ∀ n, F n ∈ closure (range F))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq ε hε
  obtain ⟨x, hx⟩ := sep (φ N) (φ (N + 1)) (hφ.injective.ne (by omega))
  exact (not_lt_of_ge (hx.trans (BoundedContinuousFunction.dist_coe_le_dist x)))
    (hN N (Nat.le_refl _) (N + 1) (Nat.le_succ N))

#print axioms separatedEvaluations_not_compact
end KlisseQ35
