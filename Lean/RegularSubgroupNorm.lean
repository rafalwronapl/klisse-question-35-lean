import CosetOperatorNorm

open scoped ENNReal BigOperators
namespace KlisseQ35

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev RegularL2 (α : Type*) := lp (fun _ : α => ℂ) 2

private def lpPullback {α β : Type*} (e : α ≃ β) (f : RegularL2 β) : RegularL2 α := by
  refine ⟨fun x => f (e x), ?_⟩
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  exact (memℓp_gen_iff hp).mpr (e.summable_iff.mpr ((lp.memℓp f).summable hp))

private def lpReindex {α β : Type*} (e : α ≃ β) : RegularL2 β ≃ₗᵢ[ℂ] RegularL2 α := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let A : RegularL2 β →ₗᵢ[ℂ] RegularL2 α :=
    { toLinearMap :=
        { toFun := lpPullback e
          map_add' := by intro f g; ext x; rfl
          map_smul' := by intro r f; ext x; rfl }
      norm_map' := by
        intro f
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        have hh := e.tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)
        change (∑' x : α, ‖lpPullback e f x‖ ^ (2 : ℝ≥0∞).toReal) = _ at hh
        rw [← lp.norm_rpow_eq_tsum hp, ← lp.norm_rpow_eq_tsum hp, ht,
          Real.rpow_two, Real.rpow_two] at hh
        simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hh }
  apply LinearIsometryEquiv.ofSurjective A
  intro f
  refine ⟨lpPullback e.symm f, ?_⟩
  ext x
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

private theorem lpReindex_apply {α β : Type*} (e : α ≃ β)
    (f : RegularL2 β) (x : α) : lpReindex e f x = f (e x) := rfl

variable {G : Type*} [Group G]

def regularTranslation (g : G) : RegularL2 G →L[ℂ] RegularL2 G :=
  (lpReindex (Equiv.mulLeft g⁻¹)).toLinearIsometry.toContinuousLinearMap

theorem regularTranslation_apply (g : G) (f : RegularL2 G) (x : G) :
    regularTranslation g f x = f (g⁻¹ * x) := rfl

def regularFiniteSum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → G) :
    RegularL2 G →L[ℂ] RegularL2 G :=
  ∑ i ∈ s, c i • regularTranslation (g i)

theorem regularFiniteSum_apply {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (g : ι → G) (f : RegularL2 G) (x : G) :
    regularFiniteSum s c g f x = ∑ i ∈ s, c i * f ((g i)⁻¹ * x) := by
  classical
  unfold regularFiniteSum
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change c i * f ((g i)⁻¹ * x) + ((∑ j ∈ s, c j • regularTranslation (g j)) f) x = _
    rw [ih]

private theorem rightCosetProduct_symm_mul (H : Subgroup G) (h : H) (q : RightCoset H) (k : H) :
    (rightCosetProduct H).symm (q, h*k) =
      (h : G) * (rightCosetProduct H).symm (q,k) := by
  change ((h : G) * (k : G)) * q.out = (h : G) * ((k : G) * q.out)
  exact mul_assoc _ _ _

/-- Extending a finite sum of subgroup translations to the ambient
regular representation preserves its operator norm. -/
theorem regularFiniteSum_subgroup_norm (H : Subgroup G) (s : Finset H) (c : H → ℂ) :
    ‖regularFiniteSum s c (fun h => (h : G))‖ =
      ‖regularFiniteSum s c (fun h : H => h)‖ := by
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI : Nonempty (RightCoset H) := ⟨Quotient.mk _ 1⟩
  let E := lpReindex (rightCosetProduct H).symm
  let T := regularFiniteSum s c (fun h => (h : G))
  let B := regularFiniteSum s c (fun h : H => h)
  let A := E.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp E.symm.toLinearIsometry.toContinuousLinearMap)
  have hA (f) : A f = E (T (E.symm f)) := rfl
  have hnorm : ‖A‖ = ‖T‖ := by
    apply le_antisymm
    · apply A.opNorm_le_bound (norm_nonneg _)
      intro f
      rw [hA, E.norm_map, ← E.symm.norm_map f]
      exact T.le_opNorm _
    · apply T.opNorm_le_bound (norm_nonneg _)
      intro f
      have hh := A.le_opNorm (E f)
      simpa only [hA, E.symm_apply_apply, E.norm_map] using hh
  have hact (f) (q : RightCoset H) : lpTwoSection (A f) q = B (lpTwoSection f q) := by
    ext x
    change (A f) (q,x) = _
    rw [hA]
    change (T (E.symm f)) ((rightCosetProduct H).symm (q,x)) = _
    dsimp only [T,B]
    rw [regularFiniteSum_apply, regularFiniteSum_apply]
    apply Finset.sum_congr rfl
    intro h hh
    congr 1
    change E.symm f ((h : G)⁻¹ * (rightCosetProduct H).symm (q,x)) = f (q,h⁻¹*x)
    rw [← H.coe_inv h, ← rightCosetProduct_symm_mul H]
    change E.symm f ((rightCosetProduct H).symm (q,h⁻¹*x)) = f (q,h⁻¹*x)
    exact congrArg (fun v : RegularL2 (RightCoset H × H) => v (q,h⁻¹*x))
      (E.apply_symm_apply f)
  exact hnorm.symm.trans (lpTwo_block_operator_norm A B hact)

#print axioms regularFiniteSum_subgroup_norm
end
end KlisseQ35