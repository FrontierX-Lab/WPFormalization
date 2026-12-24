import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPencilFrame

/-! Every geometric stable curve has compatible affine power bases with vanishing
first cohomology, in the coordinate language needed for successive small extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves.PencilLift

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)

set_option maxRecDepth 3800 in
set_option maxHeartbeats 1500000 in
-- The geometric and coordinate presentations of the same line have distinct module structures.
/-- The two affine chart bases and the positive-power cocycle surjectivity come
from one pencil on the actual curve, without changing the curve or its base. -/
theorem exists_stablePencilAffineFrame (hr : 2 < 2 * g + n) :
    ∃ (C : Coordinates F.prestable.curve) (m r : ℕ), Difference C.g C.V 1 ∧
      Nonempty (AffineFrame F.prestable.projection C (weight m r) none) := by
  let p := F.prestable.projection
  let _ : HasExt (AdditiveSheaves F.prestable.curve) := structureHasExt F.prestable.curve
  let _ : IsProper p := F.prestable.proper
  let _ : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  let B := actualStableLogarithmicFiniteFrames_arbitraryBase F
  let O := stableOpens F B
  obtain ⟨d, hd, s, t, hs, ht, hc, m, r, _, _, ⟨b⟩⟩ := exists_stablePencilFrame F B hr
  let u := stablePower F B d
  have hu (i j) : IsUnit (u i j) := (actualOpenFrameTransition O B.frame i j).isUnit.pow d
  refine ⟨fromSections O u hu s t hs ht hc, m, r, difference_of_H1 O u B.covers hu s t hc ?_,
    ⟨affineFrame p O u (fun i => (B.opens i).property) hu s t hs ht hc b⟩⟩
  change Subsingleton (actualNativeAffineModuleCohomology p
    (actualZariskiGluedLine O (fun i j => u i j ^ 1)) 1)
  rw [show (fun i j => u i j ^ 1) = u from funext fun _ => funext fun _ => pow_one _]
  exact (actualStableGeometricLogarithmic_uniformVanishing F B hr d hd).1

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
