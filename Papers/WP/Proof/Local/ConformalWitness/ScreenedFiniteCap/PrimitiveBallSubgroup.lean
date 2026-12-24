import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedWaistLift
import Papers.WP.Proof.Local.BallBorel.Reconstruction

/-! One actual bounded retained cap already supplies all of its deck
stabilizer within the exact primitive-window reconstruction of W.1. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

open Set Metric
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Statements
open WP.V5.Local.BallBorel WP.V5.Local.Factorial WP.V5.Local.WindowGroup

/-- The original primitive holonomy window includes the entire actual
stabilizer of every qualifying bounded retained separating cap whose
root and diameter fit its budget. -/
theorem waistSideGroup_le_primitiveBallGroup
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (r : ℝ≥0) (hfin : (primitiveWindow p.val.1.1.val.group (4 * (r : ℝ) + 1)).Finite)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (t D ε : ℝ) (ht : 0 ≤ t) (hD : 0 ≤ D) (hε : 0 < ε) (hRoot : ¬waistSideDeepCusp p t)
    (hDist : ∀ y ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) y) (projection (waistSideGroup p) p.val.2) ≤ D)
    (hBudget : 2 * (dist UpperHalfPlane.I p.val.2 + (D + ε)) ≤ 4 * (r : ℝ)) :
    (waistSideGroup p).val.group ≤
      (generatedSurface (primitiveGoodConfiguration p.val.1.1 (4 * (r : ℝ) + 1) hfin)).val.group := by
  let Γ := p.val.1.1
  let G := waistSideGroup p
  obtain ⟨hX, hOrbit⟩ := waistRetainedLift_root_orbit p l t hRoot
  have hGen := rootWindow_generates_of_bounded_connected_lift G p.val.2 D ε hD hε
    (waistRetainedLift p t) (waistRetainedLift_preconnected p l hSimple t ht) hX hOrbit hDist
  rw [← hGen]
  apply (Subgroup.closure_le _).mpr
  intro g hg
  have hgΓ : g ∈ Γ.val.group := waistSideStabilizer_le p hg.1
  have hgD : displacement g ≤ 4 * (r : ℝ) := (show displacement g ≤ _ from hg.2).trans hBudget
  exact primitive_short_recovery Γ r hfin g hgΓ hgD

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
