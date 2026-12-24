import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpatialShapeRanks
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointing

/-! Each original black edge retains both of its actual darts under
the new ordered red contour coordinates. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (r : Option V)

/-- The genuine dart is its actual decreasing direction together
with the bit indicating whether that orientation was reversed. -/
def repointedDartEquiv : RepointedDescendingDart c r × Bool ≃ Dart n where
  toFun x := if x.2 then dartFlip x.1.val else x.1.val
  invFun x :=
    let d := (c.repointedDescendingDartEquivRank r).symm x.1
    (d, x.2 != d.val.2)
  left_inv := by
    rintro ⟨d,b⟩
    have hRank : (c.repointedDescendingDartEquivRank r).symm d.val.1 = d :=
      (c.repointedDescendingDartEquivRank r).symm_apply_apply d
    cases b
    · change ((c.repointedDescendingDartEquivRank r).symm d.val.1,
        d.val.2 != ((c.repointedDescendingDartEquivRank r).symm d.val.1).val.2) = (d,false)
      rw [hRank]
      cases d.val.2 <;> rfl
    · change ((c.repointedDescendingDartEquivRank r).symm d.val.1,
        (!d.val.2) != ((c.repointedDescendingDartEquivRank r).symm d.val.1).val.2) = (d,true)
      rw [hRank]
      cases d.val.2 <;> rfl
  right_inv := by
    rintro ⟨i,b⟩
    let d := (c.repointedDescendingDartEquivRank r).symm i
    have hd : d.val.1 = i := (c.repointedDescendingDartEquivRank r).apply_symm_apply i
    change (if b != d.val.2 then dartFlip d.val else d.val) = (i,b)
    have he : d.val = (i,d.val.2) := Prod.ext hd rfl
    rw [he]
    cases b <;> cases d.val.2 <;> rfl

variable (p : c.OppositeCornerPairing) (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

variable (start : RepointedDescendingDart c r)

/-- The actual spatial traversal ranks of the recovered labelled tree. -/
abbrev RepointedMarkedTreeRank : Type :=
  PlaneSpatialRank (originalPlaneSpatialTree (c.repointedPlaneLabelledTree p r m hN hV root hRoot start)) 0

/-- The original rank identifies the corresponding real decreasing dart. -/
def repointedMarkedTree_downAt : RepointedMarkedTreeRank c r p m hN hV root hRoot start ≃ RepointedDescendingDart c r :=
  (c.repointedMarkedTree_visitIndex p r m hN hV root hRoot start).trans
    (c.repointedContourIndex p r m hN hV root hRoot start)

/-- The actual original black darts in the coordinates of the newly
recovered labelled plane contour. -/
def repointedMarkedTree_dartEquiv : RepointedMarkedTreeRank c r p m hN hV root hRoot start × Bool ≃ Dart n :=
  let downs := repointedMarkedTree_downAt c r p m hN hV root hRoot start
  (Equiv.prodCongr downs (Equiv.refl Bool)).trans (c.repointedDartEquiv r)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

#check WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour.repointedMarkedTree_downAt
#check WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour.repointedMarkedTree_dartEquiv
