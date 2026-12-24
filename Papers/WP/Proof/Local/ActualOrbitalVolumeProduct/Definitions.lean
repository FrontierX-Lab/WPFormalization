import Papers.WP.Proof.Local.ActualRootFibreNormalization.Root
import Papers.WP.Proof.Local.ActualOrbitalChildProduct.Product

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalVolume
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

/-- The SAME actual normalized root orbital average, with its COMPLETE
physical half-side catalogue, including both germs of every loop. The empty
positive-boundary case is zero, matching the actual joint-family branch. -/
def rootAverage
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    (M:HuangBorderedModuliFamily.{u,v,w} G) {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (x:PositiveLengths r) (f:ℝ→ℝ) (T:ℝ) : ℝ :=
  let k:=Fintype.card (CarrierSide D c)
  let lab:Fin k≃CarrierSide D c:=(Fintype.equivFin (CarrierSide D c)).symm
  if _hk:0<k then
    huangCarrierFibre G M (D.genus c) (cuspCount D c) k
      (carrier_boundaryCount D c lab ▸st c) (fun i=>x.val (edgeOf D c lab i)) f T
  else 0

end WP.V5.OrbitalVolume
