import Papers.WP.Proof.Local.BasedCarrier.BasedWordBudget

/-! Apply the existing independently classical supporting creator to the
actual closed-word graph in the CONNECTED NONANNULAR case. This does not turn
individual free-class containment into common based-subgroup membership. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical
namespace WP.V5.Local.BasedCarrier
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (P : SupportingPieceClassics B hc)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
  (hne : (closedWordCatalog B.surface hc h B.curves W D).Nonempty)
  (hconn : IsPreconnected (⋃ w : axialWords W, closedWordTrace B.surface w.val))
  (hnonan : 2 ≤ (closedWordCatalog B.surface hc h B.curves W D).card ∨
    ∃ c ∈ closedWordCatalog B.surface hc h B.curves W D, ¬SimpleTrace B c)

/-- The creator is the pre-existing actual ordinary geometry producer, and
its input catalog is the SAME source's literal closed-word catalog. -/
def wordSupport : SupportingPieceData B (closedWordCatalog B.surface hc h B.curves W D) :=
  P.support _ hne (by
    change IsPreconnected (⋃ c ∈ closedWordCatalog B.surface hc h B.curves W D, B.curves.trace c)
    rw [closedWordCatalog_trace]
    exact hconn) hnonan

theorem wordSupport_contains (w : axialWords W) :
    closedWordTrace B.surface w.val ⊆
      (wordSupport B hc h P W D hne hconn hnonan).piece.point ''
        intrinsicInterior (wordSupport B hc h P W D hne hconn hnonan).piece.model := by
  rw [← closedWordClass_trace B.surface hc h B.curves W D w]
  apply (wordSupport B hc h P W D hne hconn hnonan).contains
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩

/-- Trace-support minimality is a real region statement. It deliberately
concludes no actual common coset or pi_1 membership for the based tuple. -/
theorem wordSupport_minimal (Q : IntrinsicPiece B)
    (hQreg : IntrinsicRegionData B Q) (hQbd : IntrinsicBoundaryData B Q)
    (hQ : ∀ w : axialWords W,
      closedWordTrace B.surface w.val ⊆ Q.point '' intrinsicInterior Q.model) :
    (wordSupport B hc h P W D hne hconn hnonan).piece.point ''
        intrinsicInterior (wordSupport B hc h P W D hne hconn hnonan).piece.model ⊆
      Q.point '' intrinsicInterior Q.model := by
  apply (wordSupport B hc h P W D hne hconn hnonan).minimal Q hQreg hQbd
  intro c hc'
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hc'
  rw [closedWordClass_trace]
  exact hQ w

end WP.V5.Local.BasedCarrier
