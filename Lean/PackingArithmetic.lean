import Std

namespace KlisseQ35

/-- Two twice-radius packing balls have disjoint support if the underlying
metric radius values are bounded by the positive distance of their centers. -/
theorem packingRadiiDisjoint (dx dy d : Nat) (hd : 0 < d)
    (hx : dx ≤ d) (hy : dy ≤ d) :
    2 * (dx / 6) + 2 * (dy / 6) < d := by
  omega

/-- The arithmetic jump bound used after packing. -/
theorem packingJumpBound (dx : Nat) :
    1 + 2 * dx ≤ 12 * (1 + dx/6) := by
  omega

/-- A ball shifted toward the outer center fits inside the outer ball
and inside the packing ball. Inputs are the distances along a geodesic. -/
theorem shiftedBallFits (radius original : Nat) (h : original ≤ radius)
    (s : Nat) (hs : s ≤ radius) :
    original - min s original + s ≤ radius ∧ min s original + s ≤ 2*s := by
  omega

#print axioms packingRadiiDisjoint
#print axioms packingJumpBound
#print axioms shiftedBallFits

end KlisseQ35
