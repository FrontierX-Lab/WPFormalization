import Papers.WP.Proof.Local.CuspLargeAllocationMean.Complete
import Papers.WP.Proof.Local.NonsimpleFirstMean.Density

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.CuspAllocation
open WP.V5.NonsimpleFirstMean
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalRankless
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.Stage1.RootedGenus WP.V5.RootRegularity WP.V5.OuterAssembly
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFiniteMean WP.V5.OrbitalPartition

/-- SAME actual normalized WP source: the actual complete-kernel NN
formula with the total-complexity zero branch removed by intrinsic support.
All positive repetitions and both loop slots remain literal. -/
theorem original_nonsimple_probability_NN_cusp
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)(hn:3≤n)
    (T:ℝ) (hT:0≤T) (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ)) (hCusp:⌊2*T/Real.pi⌋₊+2<n)
    (f:ℝ→ℝ) (B:ℝ) (hf:HuangTest f T B) (hNonneg:∀x,0≤f x) :
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂wpProbability G g n)=
    ∑k:Fin (⌊2*T/Real.pi⌋₊+3),(k.val.factorial:ℝ≥0∞)⁻¹*
      ∑h:Fin (⌊2*T/Real.pi⌋₊+3),∑a:Fin (⌊2*T/Real.pi⌋₊+3),
        ∑p:SlotPattern k.val,if st:WP.Stable h.val (a.val+k.val) then
          ∫⁻y:PositiveLengths (Fintype.card p.Edge),
            ENNReal.ofReal (patternDensity M p h.val a.val st f T g n y)
            ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T)
        else 0:=by
  have hst:WP.Stable g n:=hg
  have hV:=WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst (by omega)
  have hm:G.wpMeasure g n (fun _=>0) univ=ENNReal.ofReal (cuspVolume G g n):=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hst (by simp))).symm
  let c:ℝ≥0∞:=(ENNReal.ofReal (cuspVolume G g n))⁻¹
  have hc:c≠⊤:=ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
  have hstart:(∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂wpProbability G g n)=c*(∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂G.wpMeasure g n (fun _=>0)):=by
    rw [wpProbability,lintegral_smul_measure,hm]
    rfl
  rw [hstart,original_nonsimple_wp_complete_kernel_cusp A hcA W0 Slices M N Top hst hn T hT hComplex hCusp f B hf hNonneg,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [←mul_assoc,mul_comm c, mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _hh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  by_cases hb:2*h.val+a.val+k.val≤⌊2*T/Real.pi⌋₊+2
  · rw [ite_eq_left hb,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _hp
    by_cases st:WP.Stable h.val (a.val+k.val)
    · rw [dite_eq_left st,dite_eq_left st]
      rw [←lintegral_const_mul' c _ hc]
      apply lintegral_congr_ae
      refine Filter.Eventually.of_forall (fun y=>?_) 
      exact normalized_pattern_integrand M p h.val a.val st f T g n hV y
    · simp only [dite_eq_right st,mul_zero]
  · rw [ite_eq_right hb,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro p _hp
    by_cases st:WP.Stable h.val (a.val+k.val)
    · rw [dite_eq_left st]
      have hz:(fun y:PositiveLengths (Fintype.card p.Edge)=>
          ENNReal.ofReal (patternDensity M p h.val a.val st f T g n y))=fun _=>0:=by
        funext y
        rw [actual_density_zero_of_budget W0 Slices M N p h.val a.val st f T B hf hb g n y,
          ENNReal.ofReal_zero]
      rw [hz]
      exact lintegral_zero
    · exact dite_eq_right st

end WP.V5.CuspAllocation
