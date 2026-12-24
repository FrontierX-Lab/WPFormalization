import Papers.WP.Proof.Local.CuspLargeAllocationMean.Volume
import Papers.WP.Proof.Local.CuspLargeRootExpansion.Actual
import Papers.WP.Proof.Local.ActualOrbitalExpanded.Measurable
import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Source

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CuspAllocation
open WP.V5.OrbitalExpanded
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalTypeBudget WP.V5.RootType WP.V5.Stage1.AnchoredMI
/-- The actual bounded root-type/matching expansion INSIDE the ORIGINAL
ambient nonsimple WP NN formula. Its source support/indices are proved,
not added as fields; auxiliary families and labels stay proof-local. -/
theorem original_nonsimple_wp_expanded_cut_formula_cusp
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n) (hn:3≤n)
    (T:ℝ) (hT:0≤T) (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ)) (hCusp:⌊2*T/Real.pi⌋₊+2<n)
    (f:ℝ→ℝ) (B:ℝ) (hf:HuangTest f T B) (hNonneg:∀x,0≤f x) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>
      ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)) ∧
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂G.wpMeasure g n (fun _=>0))=
    ∑r∈Finset.range (⌊2*T/Real.pi⌋₊+3),(r.factorial:ℝ≥0∞)⁻¹*
      ∑o:Top.Orbit g n r,Top.coefficient o*
        ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤2*T},
          ENNReal.ofReal (rootTypeExpandedValue (Top.cut o) g (Top.cut_euler o)
            (Top.cut_stable o) ⌊2*T/Real.pi⌋₊
            (fun c=>(Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) c x f T))*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
  have old:=WP.V5.CuspAllocation.original_nonsimple_wp_volume_formula_cusp
    A hcA W0 Slices M N Top hg hn T hT hComplex f B hf hNonneg
  refine ⟨old.1,old.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _hr
  congr 1
  apply Finset.sum_congr rfl
  intro o _ho
  congr 1
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall (fun x=>?_) 
  dsimp only
  apply congrArg (fun z:ℝ≥0∞=>z*∏e,ENNReal.ofReal (x.val e))
  have hn (c:Fin (Top.cut o).components):0≤(Top.cut o).volumeProduct G x.val*
      rootAverage M (Top.cut o) (Top.cut_stable o) c x f T:=
    mul_nonneg (Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
      (rootAverage_nonnegative M _ _ _ x f T hNonneg)
  exact (ENNReal.ofReal_sum_of_nonneg (fun c _=>hn c)).symm.trans
    (congrArg ENNReal.ofReal (WP.V5.CuspRootExpansion.actual_root_type_expanded_value_cusp W0 Slices M N
      (Top.cut o) (Top.cut_stable o) g (Top.cut_connected o) (Top.cut_euler o)
      x f T B hf hCusp))

end WP.V5.CuspAllocation
