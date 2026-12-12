import RegularSubgroupNorm

open scoped ENNReal BigOperators
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

/-- A character of a finite subgroup gives an actual finitely supported
eigenvector in the ambient regular representation. -/
theorem finiteSubgroup_character_eigen {G ι : Type*} [Group G]
    (H : Subgroup G) [Finite H] (χ : H →* ℂˣ)
    (s : Finset ι) (c : ι → ℂ) (g : ι → H) :
    ∃ f : RegularL2 G, f ≠ 0 ∧ regularFiniteSum s c (fun h => (g h : G)) f =
      (∑ h ∈ s, c h * (χ (g h) : ℂ)) • f := by
  classical
  let ψ (x : G) : ℂ := if h : x ∈ H then ((χ ⟨x,h⟩)⁻¹ : ℂ) else 0
  have hψ : Memℓp ψ 2 := by
    have hs : Set.Finite {x | ψ x ≠ 0} := (Set.toFinite (H : Set G)).subset (by
      intro x hx
      by_contra hn
      exact hx (by simp [ψ, show x ∉ H from hn]))
    exact (memℓp_zero hs).of_exponent_ge (by norm_num)
  let f : RegularL2 G := ⟨ψ,hψ⟩
  have hf : f ≠ 0 := by
    intro he
    have h := congrArg (fun g : RegularL2 G => g (1:G)) he
    change ψ 1 = 0 at h
    have h1 : (⟨(1:G), H.one_mem⟩ : H) = 1 := rfl
    simp [ψ, H.one_mem, h1] at h
  have eigen (h : H) (x : G) : ψ ((h : G)⁻¹*x) = (χ h : ℂ) * ψ x := by
    by_cases hx : x ∈ H
    · have hmul := H.mul_mem (H.inv_mem h.property) hx
      have he : (⟨(h : G)⁻¹*x, hmul⟩ : H) = h⁻¹ * ⟨x,hx⟩ := rfl
      simp only [ψ, dif_pos hx, dif_pos hmul, he, map_mul, map_inv, mul_inv_rev, inv_inv,
        Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    · have he : (h : G)⁻¹*x ∉ H := by
        intro hmem
        apply hx
        have hm := H.mul_mem h.property hmem
        simpa [← mul_assoc] using hm
      simp [ψ, hx, he]
  have hT : regularFiniteSum s c (fun h => (g h : G)) f =
      (∑ h ∈ s, c h * (χ (g h) : ℂ)) • f := by
    ext x
    rw [regularFiniteSum_apply]
    change (∑ h ∈ s, c h * ψ ((g h : G)⁻¹*x)) =
      (∑ h ∈ s, c h * (χ (g h) : ℂ)) * ψ x
    simp_rw [eigen, Finset.sum_mul, mul_assoc]
  exact ⟨f, hf, hT⟩

theorem finiteSubgroup_character_norm {G ι : Type*} [Group G]
    (H : Subgroup G) [Finite H] (χ : H →* ℂˣ)
    (s : Finset ι) (c : ι → ℂ) (g : ι → H) :
    ‖∑ h ∈ s, c h * (χ (g h) : ℂ)‖ ≤ ‖regularFiniteSum s c (fun h => (g h : G))‖ := by
  obtain ⟨f, hf, hT⟩ := finiteSubgroup_character_eigen H χ s c g

  have h := (regularFiniteSum s c (fun h => (g h : G))).le_opNorm f
  rw [hT, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hf)

#print axioms finiteSubgroup_character_norm
end KlisseQ35