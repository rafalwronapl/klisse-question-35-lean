import FiniteCreationL2
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open scoped BigOperators

namespace KlisseQ35

variable {Q D : Type*} [Group Q] [Group D]
variable {T : Set Q}

theorem exists_centre_at_distance [DecidableEq Q] [Infinite Q]
    (B : WordLength T) (hTfin : T.Finite) (R : ℕ) :
    ∃ h, wordDistance B 1 h = R := by
  obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finset (wordBall hTfin 1 R)
  have hfar : R ≤ wordDistance B 1 x := by
    have := mt (mem_wordBall B hTfin 1 x R).mpr hx
    omega
  obtain ⟨h, heq, _⟩ := wordDistance_geodesic B 1 x R hfar
  exact ⟨h, heq⟩

theorem radial_balls_disjoint [DecidableEq Q] (B : WordLength T) (hTfin : T.Finite)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (h k : Q) (R S : ℕ)
    (hh : wordDistance B 1 h = 4 * R) (hk : wordDistance B 1 k = 4 * S)
    (hRS : 5 * R < 3 * S) :
    Disjoint (wordBall hTfin h R) (wordBall hTfin k S) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h₁ := (mem_wordBall B hTfin h x R).mp hx₁
  have h₂ := (mem_wordBall B hTfin k x S).mp hx₂
  have hnear := wordDistance_triangle B 1 h x
  have hfar := wordDistance_triangle B 1 x k
  rw [wordDistance_symm B hT x k] at hfar
  omega

theorem exists_disjoint_radial_balls [DecidableEq Q] [Infinite Q] (B : WordLength T)
    (hTfin : T.Finite) (hT : ∀ a ∈ T, a⁻¹ ∈ T) :
    ∃ centres : ℕ → Q, (∀ i, wordDistance B 1 (centres i) = 4 * 4^i) ∧
      Pairwise (fun i j => Disjoint (wordBall hTfin (centres i) (4^i))
        (wordBall hTfin (centres j) (4^j))) := by
  classical
  choose centres hcentres using fun i : ℕ => exists_centre_at_distance B hTfin (4 * 4^i)
  refine ⟨centres, hcentres, ?_⟩
  have disjoint_of_lt (i j : ℕ) (hij : i < j) :
      Disjoint (wordBall hTfin (centres i) (4^i)) (wordBall hTfin (centres j) (4^j)) := by
    apply radial_balls_disjoint B hTfin hT _ _ _ _ (hcentres i) (hcentres j)
    have hpow : 4^(i + 1) ≤ 4^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    have hi : 0 < (4 : ℕ)^i := by positivity
    omega
  intro i j hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact disjoint_of_lt i j h
  · exact (disjoint_of_lt j i h).symm

/-- An infinite uniformly separated sequence rules out total boundedness. -/
theorem not_totallyBounded_of_separated {A : Type*} [PseudoMetricSpace A]
    (C : Set A) (z : ℕ → A) (hz : ∀ i, z i ∈ C)
    (δ : ℝ) (hδ : 0 < δ) (sep : ∀ i j, i ≠ j → δ ≤ dist (z i) (z j)) :
    ¬ TotallyBounded C := by
  classical
  intro hb
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hb (δ / 3) (by positivity)
  have chosen (n : ℕ) : ∃ a : t, dist (z n) a < δ / 3 := by
    have hz' := hcover (hz n)
    rcases Set.mem_iUnion.mp hz' with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp ha with ⟨hat, hdist⟩
    exact ⟨⟨a, hat⟩, hdist⟩
  choose f hf using chosen
  letI : Finite t := ht.to_subtype
  have hInj : Function.Injective f := by
    intro i j hij
    by_contra hn
    have h₁ := hf i
    have h₂ := hf j
    rw [← hij, dist_comm (z j)] at h₂
    have ht' := dist_triangle (z i) (f i : A) (z j)
    linarith [sep i j hn]
  letI : Finite ℕ := Finite.of_injective f hInj
  exact not_finite ℕ

theorem nonmetric_of_trace_zero_separated {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (L trace : A → ℝ) (selfAdjoint : A → Prop)
    (weakStarMetric : Prop)
    (ozawaRieffel : weakStarMetric →
      TotallyBounded {a | selfAdjoint a ∧ trace a = 0 ∧ L a ≤ 1})
    (z : ℕ → A) (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ)
    (hself : ∀ i, selfAdjoint (z i))
    (hscaleSelf : ∀ a, selfAdjoint a → selfAdjoint (M⁻¹ • a))
    (htrace : ∀ i, trace (z i) = 0)
    (hscaleTrace : ∀ a, trace (M⁻¹ • a) = M⁻¹ * trace a)
    (hscaleLip : ∀ a, L (M⁻¹ • a) = M⁻¹ * L a)
    (hLip : ∀ i, L (z i) ≤ M)
    (hSep : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖) :
    ¬ weakStarMetric := by
  intro hw
  let z' := fun i => M⁻¹ • z i
  have mem : ∀ i, z' i ∈ {a | selfAdjoint a ∧ trace a = 0 ∧ L a ≤ 1} := by
    intro i
    refine ⟨hscaleSelf _ (hself i), ?_, ?_⟩
    · simp [z', hscaleTrace, htrace]
    · rw [show z' i = M⁻¹ • z i from rfl, hscaleLip, ← div_eq_inv_mul]
      exact (div_le_one hM).mpr (hLip i)
  have sep : ∀ i j, i ≠ j → δ / M ≤ dist (z' i) (z' j) := by
    intro i j hij
    rw [dist_eq_norm, show z' i - z' j = M⁻¹ • (z i - z j) from (smul_sub _ _ _).symm,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hSep i j hij) hM.le
  exact not_totallyBounded_of_separated _ z' mem _ (div_pos hδ hM) sep (ozawaRieffel hw)

abbrev BinaryLamp := Multiplicative (ZMod 2)

def binarySwitch : BinaryLamp := Multiplicative.ofAdd 1

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The average of the regular translates by the nontrivial binary switch. -/
noncomputable def binaryAverage (regular : Wreath BinaryLamp Q → A) (U : Finset Q) : A :=
  ((U.card : ℝ)⁻¹) • ∑ x ∈ U, regular (lampSwitch x binarySwitch)

/-- The character on the lamp subgroup evaluates the two averages at -1 and 1. -/
theorem binary_averages_separated [DecidableEq Q] (regular : Wreath BinaryLamp Q → A)
    (character : ∀ U : Finset Q, ∃ eval : A →ₗ[ℝ] ℝ, (∀ a, |eval a| ≤ ‖a‖) ∧
      (∀ x, eval (regular (lampSwitch x binarySwitch)) = if x ∈ U then -1 else 1))
    (U V : Finset Q) (hU : U.Nonempty) (hV : V.Nonempty) (hUV : Disjoint U V) :
    2 ≤ ‖binaryAverage regular U - binaryAverage regular V‖ := by
  obtain ⟨eval, heval, hval⟩ := character U
  have hU₀ : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have hV₀ : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  have h₁ : eval (binaryAverage regular U) = -1 := by
    unfold binaryAverage
    rw [map_smul, map_sum]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl (fun x hx => by rw [hval, if_pos hx])]
    field_simp [hU₀]
    simp
  have h₂ : eval (binaryAverage regular V) = 1 := by
    unfold binaryAverage
    rw [map_smul, map_sum]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [hval, if_neg (fun h => Finset.disjoint_left.mp hUV h hx)])]
    field_simp [hV₀]
    simp
  have h := heval (binaryAverage regular U - binaryAverage regular V)
  rw [map_sub, h₁, h₂] at h
  norm_num at h
  exact h

private def creationSites [DecidableEq Q] (U : Finset Q) (w : Wreath BinaryLamp Q) :
    Finset Q :=
  U.filter (fun x => config w x ≠ 1)

private noncomputable def creationWeight {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (U : Finset Q) (w : Wreath BinaryLamp Q) (x : Q) : ℝ :=
  ((L.length w : ℝ) - (L.length (lampSwitch x binarySwitch * w) : ℝ)) / U.card

/-- Squared creation coefficients for the binary-lamp commutator.
For a lit output site there is exactly one possible input obtained by toggling it. -/
noncomputable def creationRowSq [DecidableEq Q] {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (U : Finset Q) (w : Wreath BinaryLamp Q) : ℝ :=
  ∑ x ∈ creationSites U w, (creationWeight L U w x)^2

/-- A squared-norm estimate on finite restrictions of the creation kernel. -/
def FiniteCreationBound [DecidableEq Q] {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (U : Finset Q) (K : ℝ) : Prop :=
  ∀ (rows cols : Finset (Wreath BinaryLamp Q)) (input : Wreath BinaryLamp Q → ℝ),
    (∀ v ∉ cols, input v = 0) →
      (∑ w ∈ rows, (∑ x ∈ creationSites U w,
        creationWeight L U w x * input (lampSwitch x binarySwitch * w))^2) ≤
          K * ∑ v ∈ cols, (input v)^2

theorem finiteCreationBound_of_row_bound [DecidableEq Q] {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (U : Finset Q) (hU : U.Nonempty) (K : ℝ) (hK : 0 ≤ K)
    (row : ∀ w, creationRowSq L U w ≤ K / U.card) :
    FiniteCreationBound L U K := by
  classical
  intro rows cols input hInput
  exact finite_creation_l2 rows cols U (creationSites U)
    (fun w => Finset.filter_subset _ _) (fun x => Equiv.mulLeft (lampSwitch x binarySwitch))
    (creationWeight L U) input hInput K hK hU row

/-- The word-length and packing estimates give the row bound needed by the
Cauchy–Schwarz estimate for the creation part of the commutator. -/
theorem binary_creation_row_bound [DecidableEq Q] {S : Set (Wreath BinaryLamp Q)}
    (L : WordLength S) (B : WordLength T) (hTfin : T.Finite)
    (hT : ∀ a ∈ T, a⁻¹ ∈ T) (c : ℝ) (hc : 0 < c)
    (hgrowth : ∀ r : ℕ, c * (1 + (r : ℝ))^2 ≤ (wordBall hTfin 1 r).card)
    (b : ℕ) (jump : ∀ (x : Q) (w : Wreath BinaryLamp Q) (a : BinaryLamp),
      |(L.length (lampSwitch x a * w) : ℤ) - (L.length w : ℤ)| ≤
        (b : ℤ) * (1 + (switchDistance (wordDistance B) x w : ℤ)))
    (h : Q) (R : ℕ) (hh : wordDistance B h 1 = 4 * R) (w : Wreath BinaryLamp Q) :
    creationRowSq L (wordBall hTfin h R) w ≤
      144 * (b : ℝ)^2 / (c * (wordBall hTfin h R).card) := by
  let U := wordBall hTfin h R
  let F := U.filter (fun x => config w x ≠ 1)
  have hu : (0 : ℝ) < U.card := by
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    refine ⟨h, (mem_wordBall B hTfin h h R).mpr ?_⟩
    simp
  have hp := word_ball_packing B hTfin hT c hc hgrowth h R hh w F
    (fun x hx => Finset.mem_filter.mp hx)
  let d := fun x => (switchDistance (wordDistance B) x w : ℝ)
  let ratio := ((b : ℝ) / U.card)^2
  have hTerm (x : Q) (hx : x ∈ F) :
      (((L.length w : ℝ) - (L.length (lampSwitch x binarySwitch * w) : ℝ)) / U.card)^2 ≤
        ratio * (1 + 2 * d x)^2 := by
    have hj : |(L.length (lampSwitch x binarySwitch * w) : ℝ) - (L.length w : ℝ)| ≤
        (b : ℝ) * (1 + d x) := by
      have h := (Int.cast_le (R := ℝ)).mpr (jump x w binarySwitch)
      simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_add,
        Int.cast_natCast, Int.cast_one, d] using h
    have hpos : 0 ≤ d x := by dsimp [d]; positivity
    have hj' : |(L.length w : ℝ) - (L.length (lampSwitch x binarySwitch * w) : ℝ)| ≤
        (b : ℝ) * (1 + 2 * d x) := by
      rw [abs_sub_comm]
      exact hj.trans (by gcongr; linarith)
    rw [show ratio * (1 + 2 * d x)^2 = (((b : ℝ) * (1 + 2 * d x)) / U.card)^2 by
      dsimp [ratio]; ring]
    rw [← sq_abs, abs_div, abs_of_pos hu]
    gcongr
  change (∑ x ∈ F, _) ≤ 144 * (b : ℝ)^2 / (c * U.card)
  calc
    _ ≤ ∑ x ∈ F, ratio * (1 + 2 * d x)^2 := Finset.sum_le_sum hTerm
    _ = ratio * ∑ x ∈ F, (1 + 2 * d x)^2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ratio * (144 * U.card / c) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by dsimp [ratio]; field_simp [hc.ne', hu.ne']

/-- Conditional assembly for Question 3.5. The word length is the shortest
length for the prescribed finite generating set of the binary wreath product.
The hypotheses on the regular representation record the analytic steps in
the reduced group C*-algebra. -/
theorem klisseQ35_of_growth_and_reduced_algebra [DecidableEq Q] [Infinite Q]
    {S : Set (Wreath BinaryLamp Q)} (Lword : WordLength S) (B : WordLength T)
    (hS : S.Finite) (hTfin : T.Finite) (hT : ∀ a ∈ T, a⁻¹ ∈ T)
    (c : ℝ) (hc : 0 < c)
    (quadraticGrowth : ∀ r : ℕ, c * (1 + (r : ℝ))^2 ≤ (wordBall hTfin 1 r).card)
    (regular : Wreath BinaryLamp Q → A) (L trace : A → ℝ)
    (selfAdjoint : A → Prop) (weakStarMetric : Prop)
    (ozawaRieffel : weakStarMetric →
      TotallyBounded {a | selfAdjoint a ∧ trace a = 0 ∧ L a ≤ 1})
    (homogeneous : ∀ r : ℝ, 0 < r → ∀ a,
      (selfAdjoint a → selfAdjoint (r • a)) ∧ trace (r • a) = r * trace a ∧
        L (r • a) = r * L a)
    (averages : ∀ U : Finset Q, U.Nonempty →
      selfAdjoint (binaryAverage regular U) ∧ trace (binaryAverage regular U) = 0)
    (character : ∀ U : Finset Q, ∃ eval : A →ₗ[ℝ] ℝ, (∀ a, |eval a| ≤ ‖a‖) ∧
      (∀ x, eval (regular (lampSwitch x binarySwitch)) = if x ∈ U then -1 else 1))
    (commutatorFromFiniteBound : ∀ (U : Finset Q), U.Nonempty → ∀ K : ℝ, 0 ≤ K →
      FiniteCreationBound Lword U K →
        L (binaryAverage regular U) ≤ 2 * Real.sqrt K) :
    ¬ weakStarMetric := by
  obtain ⟨b, hb, hjump⟩ := switch_length_jump Lword B hS hTfin hT
  obtain ⟨centres, hd, hdisj⟩ := exists_disjoint_radial_balls B hTfin hT
  let U := fun i : ℕ => wordBall hTfin (centres i) (4^i)
  let z := fun i => binaryAverage regular (U i)
  let K := 144 * (b : ℝ)^2 / c
  let M := 1 + 2 * Real.sqrt K
  have K₀ : 0 ≤ K := by dsimp [K]; positivity
  have M₀ : 0 < M := by dsimp [M]; positivity
  have hU (i : ℕ) : (U i).Nonempty :=
    ⟨centres i, (mem_wordBall B hTfin (centres i) (centres i) (4^i)).mpr (by simp)⟩
  apply nonmetric_of_trace_zero_separated L trace selfAdjoint weakStarMetric ozawaRieffel
    z M 2 M₀ (by norm_num)
  · exact fun i => (averages (U i) (hU i)).1
  · exact fun a => (homogeneous M⁻¹ (inv_pos.mpr M₀) a).1
  · exact fun i => (averages (U i) (hU i)).2
  · exact fun a => (homogeneous M⁻¹ (inv_pos.mpr M₀) a).2.1
  · exact fun a => (homogeneous M⁻¹ (inv_pos.mpr M₀) a).2.2
  · intro i
    have row : ∀ w, creationRowSq Lword (U i) w ≤ K / (U i).card := by
      intro w
      have hh := (wordDistance_symm B hT (centres i) 1).trans (hd i)
      have hr := binary_creation_row_bound Lword B hTfin hT c hc quadraticGrowth
        b hjump (centres i) (4^i) hh w
      simpa [U, K, div_div] using hr
    have hFinite := finiteCreationBound_of_row_bound Lword (U i) (hU i) K K₀ row
    exact (commutatorFromFiniteBound (U i) (hU i) K K₀ hFinite).trans (by dsimp [M]; linarith)
  · intro i j hij
    exact binary_averages_separated regular character (U i) (U j) (hU i) (hU j) (hdisj hij)

#print axioms klisseQ35_of_growth_and_reduced_algebra

#print axioms binary_averages_separated
#print axioms binary_creation_row_bound

#print axioms exists_disjoint_radial_balls
#print axioms nonmetric_of_trace_zero_separated

end KlisseQ35