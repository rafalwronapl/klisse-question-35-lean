import LengthOperatorDomain
import Q35StateObstruction
import Mathlib.Topology.MetricSpace.Equicontinuity

open Set
open scoped BoundedContinuousFunction ENNReal

set_option maxHeartbeats 1500000

namespace KlisseQ35

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private abbrev W (Q : Type*) [Group Q] := Wreath BinaryLamp Q

/-- The commutator unit ball of the complex group algebra in the
left regular representation. -/
def ConnesUnitBall {G : Type*} [Group G] {S : Set G} (L : WordLength S) :=
  { A : reducedRegularAlgebra G //
    A.val ∈ Submodule.span ℂ (Set.range (regularTranslation (G := G))) ∧
    ∃ C, isLengthCommutator L A.val C ∧ ‖C‖ ≤ 1 }

/-- The extended Connes distance on the state space of the reduced group algebra. -/
def connesEDist {Q : Type*} [Group Q] {S : Set (W Q)} (L : WordLength S)
    (x y : LampStates Q) : ℝ≥0∞ :=
  ⨆ A : ConnesUnitBall L, edist (x.val A.val) (y.val A.val)

/-- The topology of the extended word-length Connes distance. -/
@[reducible] def connesPseudoEMetricSpace {Q : Type*} [Group Q] {S : Set (W Q)} (L : WordLength S) :
    PseudoEMetricSpace (LampStates Q) :=
  PseudoEMetricSpace.ofEDist (connesEDist L)
    (by intro x; simp [connesEDist])
    (by intro x y; simp only [connesEDist, edist_comm])
    (by
      intro x y z
      refine iSup_le fun A => (edist_triangle _ (y.val A.val) _).trans ?_
      exact add_le_add
        (le_iSup (fun b : ConnesUnitBall L => edist (x.val b.val) (y.val b.val)) A)
        (le_iSup (fun b : ConnesUnitBall L => edist (y.val b.val) (z.val b.val)) A))

private theorem regularSwitchAverage_mem_groupAlgebra {Q : Type*} [Group Q] [DecidableEq Q]
    (U : Finset Q) :
    regularSwitchAverage U ∈ Submodule.span ℂ (Set.range (regularTranslation (G := W Q))) := by
  unfold regularSwitchAverage regularFiniteSum
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  exact Submodule.subset_span (mem_range_self _)

private theorem regularSwitchAverage_norm_le_one {Q : Type*} [Group Q] [DecidableEq Q]
    (U : Finset Q) : ‖regularSwitchAverage U‖ ≤ 1 := by
  classical
  unfold regularSwitchAverage regularFiniteSum
  apply (norm_sum_le _ _).trans
  have htranslation (g : W Q) : ‖regularTranslation g‖ ≤ 1 := by
    refine (regularTranslation g).opNorm_le_bound zero_le_one fun f => ?_
    unfold regularTranslation
    rw [one_mul]
    exact le_of_eq (LinearIsometry.norm_map _ _)
  calc
    _ ≤ ∑ _x ∈ U, (U.card : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (htranslation (lampSwitch x binarySwitch)) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 1 := by
      by_cases h : U.card = 0
      · simp [h]
      · simp [h]

private theorem complex_re_edist_le (a b : ℂ) : edist a.re b.re ≤ edist a b := by
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm (a - b))

/-- A bound for the actual Connes distance using any bounded commutator for an average. -/
theorem reducedSwitchAverage_edist_le_connes {Q : Type*} [Group Q] [DecidableEq Q]
    [DecidableEq (W Q)]
    {S : Set (W Q)} (L : WordLength S) (U : Finset Q) (M : ℝ) (hM : 0 < M)
    (C : RegularL2 (W Q) →L[ℂ] RegularL2 (W Q)) (hC : ‖C‖ ≤ M)
    (hentry : ∀ w v : W Q,
      C (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w =
        (L.length w : ℂ) * regularSwitchAverage U
          (lp.single (E := fun _ : W Q => ℂ) 2 v 1) w -
          regularSwitchAverage U
            ((L.length v : ℂ) • lp.single (E := fun _ : W Q => ℂ) 2 v 1) w)
    (x y : LampStates Q) :
    edist ((x.val (reducedSwitchAverage U)).re / M)
      ((y.val (reducedSwitchAverage U)).re / M) ≤ connesEDist L x y := by
  let k := ((M⁻¹ : ℝ) : ℂ)
  let a := k • reducedSwitchAverage U
  let c := k • C
  have ha : a.val = k • regularSwitchAverage U := rfl
  have hc : ‖c‖ ≤ 1 := by
    change ‖k • C‖ ≤ 1
    rw [norm_smul, show ‖k‖ = M⁻¹ by simp [k, abs_of_pos hM]]
    calc
      _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hd : isLengthCommutator L a.val c := by
    change isLengthCommutator L (k • regularSwitchAverage U) (k • C)
    apply isLengthCommutator_of_delta
    intro w v
    simp only [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [hentry]
    ring
  have ha_mem : a.val ∈ Submodule.span ℂ (Set.range (regularTranslation (G := W Q))) := by
    rw [ha]
    exact Submodule.smul_mem _ _ (regularSwitchAverage_mem_groupAlgebra U)
  let A : ConnesUnitBall L := ⟨a, ha_mem, c, hd, hc⟩
  have hscaled (z : LampStates Q) : (z.val A.val).re = (z.val (reducedSwitchAverage U)).re / M := by
    change (z.val (k • reducedSwitchAverage U)).re = _
    rw [map_smul, smul_eq_mul, Complex.mul_re]
    simp only [k, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, div_eq_mul_inv]
    exact mul_comm _ _
  calc
    _ = edist (x.val A.val).re (y.val A.val).re :=
      congrArg₂ edist (hscaled x).symm (hscaled y).symm
    _ ≤ edist (x.val A.val) (y.val A.val) := complex_re_edist_le _ _
    _ ≤ connesEDist L x y := le_iSup (fun b : ConnesUnitBall L => edist (x.val b.val) (y.val b.val)) A

#print axioms reducedSwitchAverage_edist_le_connes

/-- Under quadratic lower growth, the actual extended Connes distance of
the binary wreath product induces a topology different from weak-star. -/
theorem binaryConnes_topology_ne_weakStar_of_quadratic_growth
    {Q : Type*} [Group Q] [DecidableEq Q] [Infinite Q] [DecidableEq (W Q)]
    {S : Set (W Q)} {T : Set Q} (L : WordLength S) (B : WordLength T)
    (hS : S.Finite) (hTfin : T.Finite) (hT : ∀ a ∈ T, a⁻¹ ∈ T)
    (c : ℝ) (hc : 0 < c)
    (growth : ∀ r : ℕ, c * (1 + (r : ℝ))^2 ≤ (wordBall hTfin 1 r).card) :
    (connesPseudoEMetricSpace L).toUniformSpace.toTopologicalSpace ≠
      (inferInstance : TopologicalSpace (LampStates Q)) := by
  classical
  intro heq
  have hweak : @IsCompact (LampStates Q) inferInstance Set.univ := by
    letI : CompactSpace (LampStates Q) :=
      isCompact_iff_compactSpace.mp (reducedRegularStates_isCompact (W Q))
    exact isCompact_univ
  have hcompact : @IsCompact (LampStates Q)
      (connesPseudoEMetricSpace L).toUniformSpace.toTopologicalSpace Set.univ := by
    rw [heq]
    exact hweak
  letI : PseudoEMetricSpace (LampStates Q) := connesPseudoEMetricSpace L
  letI : TopologicalSpace (LampStates Q) :=
    (connesPseudoEMetricSpace L).toUniformSpace.toTopologicalSpace
  letI : CompactSpace (LampStates Q) := ⟨hcompact⟩
  obtain ⟨U, M, hM, hu, hd, _, hcomm⟩ := binary_regular_disjoint_sequence L B hS hTfin hT c hc growth
  let F (i : ℕ) (x : LampStates Q) : ℝ := ((x.val (reducedSwitchAverage (U i))).re / M)
  have hlip (i : ℕ) : LipschitzWith 1 (F i) := by
    intro x y
    obtain ⟨C, hC, hentry⟩ := hcomm i
    simpa only [ENNReal.coe_one, one_mul] using
      (reducedSwitchAverage_edist_le_connes L (U i) M hM C hC hentry x y)
  let f (i : ℕ) : LampStates Q →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨F i, (hlip i).continuous⟩
  have equi : Equicontinuous ((↑) : Set.range f → LampStates Q → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    rw [uniformity_basis_edist.uniformEquicontinuous_iff uniformity_basis_edist]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro x y hxy g
    obtain ⟨i, hi⟩ := g.property
    change edist (g.val x) (g.val y) < ε
    rw [← hi]
    exact (by simpa only [ENNReal.coe_one, one_mul] using hlip i x y :
      edist (F i x) (F i y) ≤ edist x y).trans_lt hxy
  have hb (i : ℕ) (x : LampStates Q) : dist (f i x) 0 ≤ M⁻¹ := by
    change dist (F i x) 0 ≤ M⁻¹
    rw [Real.dist_eq, sub_zero, show F i x = (x.val (reducedSwitchAverage (U i))).re / M from rfl,
      abs_div, abs_of_pos hM, inv_eq_one_div]
    apply div_le_div_of_nonneg_right _ hM.le
    exact (Complex.abs_re_le_norm _).trans
      ((x.property.1 _).trans (regularSwitchAverage_norm_le_one (U i)))
  have hcl := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M⁻¹)
    (isCompact_closedBall _ _) (Set.range f) (by
      rintro _ x ⟨i, rfl⟩
      exact hb i x) equi
  obtain ⟨g, _, φ, hφ, hf⟩ := hcl.isSeqCompact
    (fun n => subset_closure (mem_range_self n) : ∀ n, f n ∈ closure (Set.range f))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq (2 / M) (by positivity)
  have hne : φ N ≠ φ (N + 1) := hφ.injective.ne (by omega)
  obtain ⟨ψ, hψ, hval⟩ := reducedSwitchAverage_state_separation
    (U (φ N)) (U (φ (N + 1))) (hu _) (hu _) (hd _ _ hne)
  let x : LampStates Q := ⟨ψ, hψ⟩
  have hsep : 2 / M ≤ dist (f (φ N) x) (f (φ (N + 1)) x) := by
    have hreal := congrArg Complex.re hval
    change (ψ (reducedSwitchAverage (U (φ N)))).re -
      (ψ (reducedSwitchAverage (U (φ (N + 1))))).re = -2 at hreal
    change 2 / M ≤ dist (F (φ N) x) (F (φ (N + 1)) x)
    rw [Real.dist_eq]
    change 2 / M ≤ |(ψ (reducedSwitchAverage (U (φ N)))).re / M -
      (ψ (reducedSwitchAverage (U (φ (N + 1))))).re / M|
    rw [← sub_div, hreal, abs_div, abs_of_pos hM]
    norm_num
  exact (not_lt_of_ge (hsep.trans (BoundedContinuousFunction.dist_coe_le_dist x)))
    (hN N (Nat.le_refl _) (N + 1) (Nat.le_succ N))

#print axioms binaryConnes_topology_ne_weakStar_of_quadratic_growth

end

end KlisseQ35
