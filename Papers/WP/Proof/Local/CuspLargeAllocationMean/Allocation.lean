import Papers.WP.Proof.Local.CuspLargeAllocationMean.Expanded
import Papers.WP.Proof.Local.ActualOrbitalAllocation.Measurable
import Papers.WP.Proof.Local.ActualOrbitalExpanded.Input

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
open WP.V5.OrbitalAllocation
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.CutOrbital

open WP.V5.RootFibre WP.V5.OrbitalChildProduct

open WP.V5.OrbitalVolume WP.V5.CutOrbital
open WP.V5.OrbitalTypeBudget WP.V5.RootType WP.V5.Stage1.AnchoredMI
open WP.V5.OrbitalExpanded WP.V5.OrbitalBoundedClass
open WP.V5.RootCuspClass WP.V5.CutEdgeReindex WP.V5.GlobalAllocation
open WP.V5.SourceSlotRealization WP.V5.SourceLabels WP.Critical

/-- The ORIGINAL ambient nonsimple NN WP integral, now with ALL original
cut classes eliminated and the COMPLETE finite source allocations INSIDE
the physical length integral. No L1/mean/result field is supplied. -/
theorem original_nonsimple_wp_allocation_integral_cusp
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
      ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤2*T},
        (∑k:Fin (⌊2*T/Real.pi⌋₊+3),(k.val.factorial:ℝ≥0∞)⁻¹*
          ∑h:Fin (⌊2*T/Real.pi⌋₊+3),∑a:Fin (⌊2*T/Real.pi⌋₊+3),
            if 2*h.val+a.val+k.val≤⌊2*T/Real.pi⌋₊+2 then
              ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
                ∑e:Fin r≃Fin (Fintype.card p.Edge),
                  ENNReal.ofReal ((edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
                    rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
                      (allocated_descriptor_stable p g h.val z.val e) (root p) x f T)
            else 0)*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=by
  have old:=original_nonsimple_wp_expanded_cut_formula_cusp A hcA W0 Slices M N Top hg hn T hT hComplex hCusp f B hf hNonneg
  refine ⟨old.1,old.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _hr
  congr 1
  let mu:Measure (PositiveLengths r):=positiveLengthMeasure.restrict {x|∀e,x.val e≤2*T}
  let F(o:Top.Orbit g n r)(x:PositiveLengths r):ℝ≥0∞:=
    ENNReal.ofReal (rootTypeExpandedValue (Top.cut o) g (Top.cut_euler o) (Top.cut_stable o)
      ⌊2*T/Real.pi⌋₊ (fun c=>(Top.cut o).volumeProduct G x.val*
        rootAverage M (Top.cut o) (Top.cut_stable o) c x f T))
  let J(x:PositiveLengths r):ℝ≥0∞:=∏e,ENNReal.ofReal (x.val e)
  have hm(o:Top.Orbit g n r):Measurable (fun x:PositiveLengths r=>F o x*J x):=
    measurable_expanded_integrand W0 Slices M N (Top.cut o) (Top.cut_stable o)
      g (Top.cut_euler o) ⌊2*T/Real.pi⌋₊ f T B hf
  have he:(∑o:Top.Orbit g n r,Top.coefficient o*(∫⁻x,F o x*J x ∂mu))=
      ∫⁻x,(∑o:Top.Orbit g n r,Top.coefficient o*F o x)*J x ∂mu:=by
    calc
      _ = ∑o:Top.Orbit g n r,∫⁻x,Top.coefficient o*(F o x*J x) ∂mu:=by
        apply Finset.sum_congr rfl
        intro o _ho
        exact (lintegral_const_mul (Top.coefficient o) (hm o)).symm
      _ = ∫⁻x,∑o:Top.Orbit g n r,Top.coefficient o*(F o x*J x) ∂mu:=
        (lintegral_finsetSum Finset.univ (fun o _=>measurable_const.mul (hm o))).symm
      _ = _ :=by
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall (fun x=>by dsimp only;rw [Finset.sum_mul];simp only [mul_assoc])
  refine he.trans ?_
  apply lintegral_congr_ae
  refine Filter.Eventually.of_forall (fun x=>?_) 
  dsimp only
  exact congrArg (fun z:ℝ≥0∞=>z*J x)
    (actual_bounded_orbital_class_NN_sum W0 Slices M N Top g ⌊2*T/Real.pi⌋₊ x f T B hf hNonneg)

end WP.V5.CuspAllocation
