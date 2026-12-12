import FiniteCharacterNorm
import BinaryCommutator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators ENNReal
namespace KlisseQ35
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Q : Type*} [Group Q] [DecidableEq Q]

private def finiteLamps (U : Finset Q) : Subgroup (Wreath BinaryLamp Q) where
  carrier := {w | cursor w = 1 ∧ ∀ x ∉ U, config w x = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change cursor a = 1 ∧ (∀ x ∉ U, config a x = 1) at ha
    change cursor b = 1 ∧ (∀ x ∉ U, config b x = 1) at hb
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    intro x hx
    simp [config_mul, ha.1, ha.2 x hx, hb.2 x hx]
  inv_mem' {a} ha := by
    change cursor a = 1 ∧ (∀ x ∉ U, config a x = 1) at ha
    refine ⟨?_, ?_⟩
    · change (cursor a)⁻¹ = 1
      simp [ha.1]
    · intro x hx
      change (config a (cursor a * x))⁻¹ = 1
      simp [ha.1, ha.2 x hx]

private theorem finiteLamps_finite (U : Finset Q) : Finite (finiteLamps U) := by
  apply Finite.of_injective (fun w : finiteLamps U => fun x : {x : Q // x ∈ U} => config w.val x)
  intro w v h
  apply Subtype.ext
  apply Subtype.ext
  apply RegularWreathProduct.ext
  · funext x
    change config w.val x = config v.val x
    by_cases hx : x ∈ U
    · exact congrFun h ⟨x,hx⟩
    · exact (w.property.2 x hx).trans (v.property.2 x hx).symm
  · exact w.property.1.trans v.property.1.symm

private noncomputable def switchIn (U : Finset Q) (x : Q) (hx : x ∈ U) : finiteLamps U :=
  ⟨lampSwitch x binarySwitch, ⟨switchCursor x binarySwitch, fun y hy =>
    switchConfig x y binarySwitch (fun he => hy (he.symm ▸ hx))⟩⟩

private def minusOneUnit : ℂˣ := ⟨-1,-1,by norm_num,by norm_num⟩

private theorem binary_cases (a : BinaryLamp) : a = 1 ∨ a = binarySwitch := by
  revert a
  change ∀ a : ZMod 2, a = 0 ∨ a = 1
  decide +kernel

private theorem binary_ne : binarySwitch ≠ 1 := by decide +kernel
private theorem binary_sq : binarySwitch * binarySwitch = 1 := by decide +kernel

private noncomputable def binarySign : BinaryLamp →* ℂˣ where
  toFun a := if a = 1 then 1 else minusOneUnit
  map_one' := by simp
  map_mul' a b := by
    rcases binary_cases a with h | h <;> rcases binary_cases b with k | k <;>
      rw [h,k] <;> simp [binary_ne, binary_sq]
    apply Units.ext
    norm_num [minusOneUnit]

private def lampAt (U : Finset Q) (x : Q) : finiteLamps U →* BinaryLamp where
  toFun w := config w.val x
  map_one' := rfl
  map_mul' w v := by
    change config (w.val * v.val) x = _
    simp [config_mul, w.property.1]

private noncomputable def siteCharacter (U A : Finset Q) : finiteLamps U →* ℂˣ :=
  ∏ x ∈ A, binarySign.comp (lampAt U x)

private theorem siteCharacter_switch (U A : Finset Q) (x : Q) (hx : x ∈ U) :
    (siteCharacter U A (switchIn U x hx) : ℂ) = if x ∈ A then -1 else 1 := by
  classical
  have he (y : Q) (hy : y ≠ x) :
      binarySign (lampAt U y (switchIn U x hx)) = 1 := by
    change binarySign (config (lampSwitch x binarySwitch) y) = 1
    rw [switchConfig _ _ _ hy, map_one]
  have hs : binarySign (lampAt U x (switchIn U x hx)) = minusOneUnit := by
    change binarySign (config (lampSwitch x binarySwitch) x) = _
    rw [switchConfig_same]
    simp [binarySign, binary_ne]
  unfold siteCharacter
  rw [MonoidHom.finset_prod_apply]
  simp only [MonoidHom.comp_apply]
  by_cases h : x ∈ A
  · rw [if_pos h, Finset.prod_eq_single_of_mem x h (fun y _ hy => he y hy), hs]
    rfl
  · rw [if_neg h, Finset.prod_eq_one (fun y hy => he y (fun he => h (he ▸ hy)))]
    rfl

/-- Disjoint nonempty batches of lamps are separated in the actual
regular operator norm by a finite sign eigenvector. -/
theorem regularSwitchAverage_difference_eigen (U V : Finset Q)
    (hU : U.Nonempty) (hV : V.Nonempty) (hd : Disjoint U V) :
    ∃ f : RegularL2 (Wreath BinaryLamp Q), f ≠ 0 ∧
      (regularSwitchAverage U - regularSwitchAverage V) f = (-2 : ℂ) • f := by
  classical
  let A := U ∪ V
  letI : Finite (finiteLamps A) := finiteLamps_finite A
  let g (x : Q) : finiteLamps A := if hx : x ∈ A then switchIn A x hx else 1
  let h : Q ⊕ Q → finiteLamps A := Sum.elim g g
  let c : Q ⊕ Q → ℂ := Sum.elim (fun _ => (U.card : ℂ)⁻¹) (fun _ => - (V.card : ℂ)⁻¹)
  have hcU : (U.card : ℂ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have hcV : (V.card : ℂ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  have hu (x : Q) (hx : x ∈ U) : x ∈ A := Finset.mem_union.mpr (Or.inl hx)
  have hv (x : Q) (hx : x ∈ V) : x ∈ A := Finset.mem_union.mpr (Or.inr hx)
  have hop : regularFiniteSum (U.disjSum V) c (fun i => (h i : Wreath BinaryLamp Q)) =
      regularSwitchAverage U - regularSwitchAverage V := by
    unfold regularSwitchAverage regularFiniteSum
    rw [Finset.sum_disjSum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro x hx
      simp [h,c,g,hu x hx, switchIn]
    · apply Finset.sum_congr rfl
      intro x hx
      simp [h,c,g,hv x hx, switchIn, neg_smul]
  have hχ : (∑ i ∈ U.disjSum V, c i * (siteCharacter A U (h i) : ℂ)) = -2 := by
    rw [Finset.sum_disjSum]
    have h₁ : ∑ x ∈ U, c (Sum.inl x) * (siteCharacter A U (h (Sum.inl x)) : ℂ) = -1 := by
      calc
        _ = ∑ _x ∈ U, (U.card : ℂ)⁻¹ * (-1) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [c,h,g,hu x hx, siteCharacter_switch, hx]
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, hcU]
    have h₂ : ∑ x ∈ V, c (Sum.inr x) * (siteCharacter A U (h (Sum.inr x)) : ℂ) = -1 := by
      calc
        _ = ∑ _x ∈ V, - (V.card : ℂ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro x hx
          have hn : x ∉ U := fun hmem => Finset.disjoint_left.mp hd hmem hx
          simp [c,h,g,hv x hx, siteCharacter_switch, hn]
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, hcV]
    rw [h₁,h₂]
    norm_num
  have ht := finiteSubgroup_character_eigen (finiteLamps A) (siteCharacter A U) (U.disjSum V) c h
  rwa [hop, hχ] at ht

theorem regularSwitchAverage_separated (U V : Finset Q)
    (hU : U.Nonempty) (hV : V.Nonempty) (hd : Disjoint U V) :
    2 ≤ ‖regularSwitchAverage U - regularSwitchAverage V‖ := by
  obtain ⟨f, hf, he⟩ := regularSwitchAverage_difference_eigen U V hU hV hd
  have hn := (regularSwitchAverage U - regularSwitchAverage V).le_opNorm f
  rw [he, norm_smul] at hn
  have htwo : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [htwo] at hn
  exact le_of_mul_le_mul_right hn (norm_pos_iff.mpr hf)

#print axioms regularSwitchAverage_separated
end KlisseQ35
