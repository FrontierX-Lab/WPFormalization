import Papers.WP.Proof.Local.ActualOrbitalTypeBudget.Partition
import Papers.WP.Proof.Combinatorics.AnchoredMI.Measurable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.OrbitalExpanded
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalTypeBudget WP.V5.RootType WP.V5.Stage1.AnchoredMI
/-- Borel regularity of the SAME actual average along the complete root
physical half-side vector, from the existing source-identified intrinsic
regularity. No measurability selector/result premise is added. -/
theorem measurable_rootAverage
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    Measurable (fun x:PositiveLengths r=>rootAverage M D st c x f T):=by
  unfold rootAverage
  dsimp only
  split_ifs with hk
  · obtain ⟨_K,_hK,hreg⟩:=Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 Slices M N
    exact (hreg (D.genus c) (cuspCount D c) _ _ hk f T B hf).1.comp (measurable_pi_iff.mpr (fun i=>
      (measurable_pi_apply (edgeOf D c (Fintype.equivFin (CarrierSide D c)).symm i)).comp
        measurable_subtype_coe))
  · exact measurable_const

/-- The complete original G volume product is its genuine finite WP
polynomial on the actual positive physical orthant. -/
theorem measurable_volumeProduct
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P} {n r:ℕ}
    (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) :
    Measurable (fun x:PositiveLengths r=>D.volumeProduct G x.val):=by
  have he:(fun x:PositiveLengths r=>D.volumeProduct G x.val)=
      (fun x:PositiveLengths r=>modelCutProduct P D x.val):=by
    funext x
    exact volumeProduct_eq_model P G D st x.val (fun i=>(x.property i).le)
  rw [he]
  exact (modelCutProduct_continuous P D).measurable.comp measurable_subtype_coe

/-- The literal first-root actual AH cut density is measurable, including
all repeated physical loop-side lengths and the complete volume product. -/
theorem measurable_root_weight
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c:Fin D.components) (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) :
    Measurable (fun x:PositiveLengths r=>D.volumeProduct G x.val*rootAverage M D st c x f T):=
  (measurable_volumeProduct D st).mul (measurable_rootAverage W0 Slices M N D st c f T B hf)

end WP.V5.OrbitalExpanded
