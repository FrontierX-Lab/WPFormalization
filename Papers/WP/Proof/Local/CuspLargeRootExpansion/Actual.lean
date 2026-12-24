import Papers.WP.Proof.Local.ActualOrbitalTypeBudget.Partition
import Papers.WP.Proof.Local.CuspLargeRootExpansion.Values
import Papers.WP.Proof.Local.SourceRootTypes.Values

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CuspRootExpansion
open WP.V5.OrbitalTypeBudget
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.CutSupport WP.V5.RootType

/-- FULL original bounded k/h/a and ALL matching source indices are derived
for the actual AH weights from the intrinsic support and exact finite
matching partition. The exact original floor and all physical source indices remain;
the actual cusp threshold is stated explicitly, including at genus zero. -/
theorem actual_root_type_expanded_value_cusp
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (g:ℕ) (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (x:PositiveLengths r) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B)
    (hCusp:⌊2*T/Real.pi⌋₊+2<n) :
    (∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),
      D.volumeProduct G x.val*rootAverage M D st c x f T)=
      rootTypeExpandedValue D g hEuler st ⌊2*T/Real.pi⌋₊
        (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T) :=by
  exact (actual_root_sum_eq_legitimate W0 Slices M N D st x f T B hf).trans
    (rootTypeExpandedValue_eq_cusp D g hConnected hEuler st ⌊2*T/Real.pi⌋₊ hCusp
      (fun c=>D.volumeProduct G x.val*rootAverage M D st c x f T)).symm

end WP.V5.CuspRootExpansion
