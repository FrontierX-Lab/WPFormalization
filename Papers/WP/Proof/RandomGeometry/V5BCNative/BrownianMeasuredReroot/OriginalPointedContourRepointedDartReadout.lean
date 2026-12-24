import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedDartCoordinates

/-! The two orientations in the real recovered contour read the same
physical dart, and reversing the rank bit flips precisely that dart. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (r : Option V)
  (p : c.OppositeCornerPairing) (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)
  (start : RepointedDescendingDart c r)

local notation "Rank" => (RepointedMarkedTreeRank c r p m hN hV root hRoot start)
local notation "E" => (repointedMarkedTree_dartEquiv c r p m hN hV root hRoot start)
local notation "F" => (repointedMarkedTree_downAt c r p m hN hV root hRoot start)

@[simp] theorem repointedMarkedTree_dartEquiv_down (i : Rank) :
    E (i,false) = (F i).val := rfl

@[simp] theorem repointedMarkedTree_dartEquiv_up (i : Rank) :
    E (i,true) = dartFlip (F i).val := rfl

theorem repointedMarkedTree_dartEquiv_flip (d : Rank × Bool) :
    E (d.1,!d.2) = dartFlip (E d) := by
  rcases d with ⟨i,b⟩
  cases b
  · rfl
  · change E (i,false) = dartFlip (E (i,true))
    rw [repointedMarkedTree_dartEquiv_down,repointedMarkedTree_dartEquiv_up]
    exact ((dartFlip : Equiv.Perm (Dart n)).left_inv (F i).val).symm

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
