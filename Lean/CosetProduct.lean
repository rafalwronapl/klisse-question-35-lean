import CosetRegular

namespace KlisseQ35
variable {G : Type*} [Group G]

def rightCosetSetoid (H : Subgroup G) : Setoid G where
  r x y := x * y⁻¹ ∈ H
  iseqv := {
    refl := fun x => by simp
    symm := fun {x y} h => by
      change x * y⁻¹ ∈ H at h
      change y * x⁻¹ ∈ H
      simpa [mul_inv_rev] using H.inv_mem h
    trans := fun {x y z} h k => by
      change x * y⁻¹ ∈ H at h
      change y * z⁻¹ ∈ H at k
      change x * z⁻¹ ∈ H
      simpa [mul_assoc] using H.mul_mem h k }

abbrev RightCoset (H : Subgroup G) := Quotient (rightCosetSetoid H)

noncomputable def rightCosetProduct (H : Subgroup G) : G ≃ RightCoset H × H where
  toFun x :=
    let q : RightCoset H := Quotient.mk _ x
    ⟨q, ⟨x * q.out⁻¹, Quotient.exact (Quotient.out_eq q).symm⟩⟩
  invFun q := (q.2 : G) * q.1.out
  left_inv x := by simp [mul_assoc]
  right_inv := by
    rintro ⟨q,h⟩
    have hq : (Quotient.mk (rightCosetSetoid H) ((h : G) * q.out) : RightCoset H) = q := by
      calc
        Quotient.mk (rightCosetSetoid H) ((h : G) * q.out) =
            Quotient.mk (rightCosetSetoid H) q.out := by
          apply Quotient.sound
          change ((h : G) * q.out) * q.out⁻¹ ∈ H
          simpa [mul_assoc] using h.property
        _ = q := Quotient.out_eq q
    apply Prod.ext hq
    apply Subtype.ext
    change ((h : G) * q.out) *
      (Quotient.mk (rightCosetSetoid H) ((h : G) * q.out)).out⁻¹ = h
    simp [hq, mul_assoc]

theorem rightCosetProduct_mul (H : Subgroup G) (h : H) (x : G) :
    rightCosetProduct H ((h : G) * x) =
      ((rightCosetProduct H x).1, h * (rightCosetProduct H x).2) := by
  have hq : Quotient.mk (rightCosetSetoid H) ((h : G) * x) =
      Quotient.mk (rightCosetSetoid H) x := by
    apply Quotient.sound
    change ((h : G) * x) * x⁻¹ ∈ H
    simpa [mul_assoc] using h.property
  apply Prod.ext hq
  apply Subtype.ext
  change ((h : G) * x) * (Quotient.mk (rightCosetSetoid H) ((h : G) * x)).out⁻¹ =
    (h : G) * (x * (Quotient.mk (rightCosetSetoid H) x).out⁻¹)
  rw [hq, mul_assoc]

#print axioms rightCosetProduct_mul
end KlisseQ35