import Papers.WP.Proof.Local.CuspLargeAllocationMean.Child
import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Product
import Papers.WP.Proof.Local.ActualOrbitalChildProduct.Source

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
open WP.V5.OrbitalVolume
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

/-- The original ambient nonsimple orbital has the literal finite actual
cut formula with the SAME normalized root average and COMPLETE physical
volume product. All actual auxiliary families/labels stay proof-local.
This NN identity alone asserts neither finite L1 nor an asymptotic mean. -/
theorem original_nonsimple_wp_volume_formula_cusp
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n) (hn:3≤n)
    (T:ℝ) (hT:0≤T) (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ))
    (f:ℝ→ℝ) (B:ℝ) (hf:HuangTest f T B) (hNonneg:∀x,0≤f x) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>
      ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)) ∧
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂G.wpMeasure g n (fun _=>0))=
    ∑r∈Finset.range (⌊2*T/Real.pi⌋₊+3),(r.factorial:ℝ≥0∞)⁻¹*
      ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
        ∫⁻x:GenuineChildCut.PositiveLengths r in {x|∀e,x.val e≤2*T},
          (∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,(Top.cut o).edgeVertex (e,b)=c),
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) c x f T))*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
  obtain ⟨F,hF,hLaw⟩:=exists_original_nonsimple_wp_child_product_cusp
    A hcA W0 Slices M N Top hg hn T hT hComplex
  refine ⟨(hLaw f B hf hNonneg).1,((hLaw f B hf hNonneg).2).trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _hr
  congr 1
  apply Finset.sum_congr rfl
  intro o _ho
  congr 1
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall (fun x=>?_)
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro c _hc
  exact root_mass_product W0 Slices M N (Top.cut o) (Top.cut_stable o) (F r o)
    (fun c hp=>((hF r o c).2.2 hp).2) (fun c=>(hF r o c).1)
    c x f T B hf
    (fun c q=>component_nonnegative_of_actual_values W0 Slices M
      (Top.cut o) (Top.cut_stable o) (F r o)
      (fun c=>(hF r o c).1) (fun c hp=>((hF r o c).2.2 hp).1)
      (fun c hp=>((hF r o c).2.2 hp).2) f T hNonneg c q)

end WP.V5.CuspAllocation
