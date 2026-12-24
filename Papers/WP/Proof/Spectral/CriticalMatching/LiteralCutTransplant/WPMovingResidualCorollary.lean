import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualExhaustion
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualSource
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFirstCuspidal
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingInitialResidual

/-! Corollary 16.2 on the original marked WP surfaces. The hypotheses list
the unresolved original isolation and retained count estimates and the
upstream conclusions of Theorem 16.1, alongside classical Harnack. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry WP.Probability WP.V5.Spectral.HeckeScalarProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.CutNeighborhood
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Critical.DisjointPants WP.V5.Stage1.EnergyIncrement
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}

/-- The original Corollary 16.2, using the registered classical Harnack
bound, K.11–K.12 actual isolation and model uniform integrability, K.19 same
source L¹ matching, and the exact count/process conclusions of Theorem 16.1. -/
theorem wp_source_moving_residual_exhaustion_corollary_16_2
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (Native : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG)
    (n : ℕ→ℕ) (hc : Tendsto (fun g=>cuspScale g (n g)) atTop (𝓝 0))
    (hStrong : Tendsto (fun g=>cuspScale g (n g)*Real.log g/Real.log (cuspScale g (n g))⁻¹) atTop atTop)
    (hMatch : ∀ a>0,Tendsto (fun g=>∫⁻ X : G.Moduli g (n g) (fun _=>0),
      let t := 1/4-a*(cuspScale g (n g))^2
      ENNReal.ofReal |(movingSourcePrefixCount hG Q g (n g) a X:ℝ)-(pantsEnergyCount H X t:ℝ)|
      ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hTail : ∀ a>0,∀ ε : ℝ,0<ε→∃ K : ℕ,∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _=>0),
        let Z := pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)
        if K<Z then (Z:ℝ≥0∞) else 0 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε)
    (hGeometry : ∀ a>0,∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _=>0)),
      Tendsto (fun g=>wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _=>0)), X∉E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k→H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k→Fin (T.cut o).components,
          (∀ i,PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i,modelEnergy (H.length (κ i))≤1/4-(a+η)*c^2 ∧
            ∃ U : Finset (Fin (n g)),H.planarSide (κ i)=some U ∧ U.card=2) ∧
          let X₀ := A.model g (n g) X
          let hX := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses X₀.surface hX X₀.curves l (physicalCut A X κ)
          ∀ (z : Fin k→ℍ), (∀ i,z i∈cutOpen l.group F) →
            (∀ i,sourceImage X₀ hX l F (z i) =
              ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
            Function.Injective (jointNeighborhoodProjection l.group (fun _=>F) z
              (fun _=>edgeResidualRadius g c+2)))
    (hLaw : LawConverges (fun g=>wpProbability G g (n g))
      (fun g=>movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id)
    (hMean : ∀ a>0,Tendsto (fun g=>∫⁻ X,
      (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
      ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))))
    (hCount : ∀ (j : ℕ) (a : ℝ),0<a→Tendsto (fun g=>wpProbability G g (n g)
      {X | movingSourcePrefixCount hG Q g (n g) a X<j}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(edgeIntensityConstant/a))*
        ∑ k ∈ Finset.range j,(edgeIntensityConstant/a)^k/(k.factorial:ℝ))))) :
    LawConverges (fun g=>wpProbability G g (n g))
      (fun g X=>(movingSourceResidualDeficitPoint hG Q g (n g) X,
        movingSourceCuspidalDeficitPoint hG Q g (n g) X)) movingEdgePoissonLaw (fun ξ=>(ξ,emptyPointMeasure)) ∧
    (∀ a>0,
      Tendsto (fun g=>∫⁻ X,(movingSourceResidualDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} ∂wpProbability G g (n g)) atTop
        (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) ∧
      Tendsto (fun g=>∫⁻ X,(movingSourceCuspidalDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} ∂wpProbability G g (n g)) atTop (𝓝 0)) ∧
    (∀ j : ℕ,Tendsto (fun g=>wpProbability G g (n g) {X | ¬∃ a>0,
      j ≤ movingSourcePrefixCount hG Q g (n g) a X ∧
      sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X=0}) atTop (𝓝 0)) ∧
    ∀ ε>0,Tendsto (fun g=>wpProbability G g (n g)
      {X | ε≤|(1/4-movingSourceCuspidalGap hG Q g (n g) X)/(cuspScale g (n g))^2|}) atTop (𝓝 0) := by
  have hp : ∀ᶠ g in atTop,0 < cuspScale g (n g) := by
    filter_upwards [tendsto_atTop.1 hStrong (1:ℝ)] with g hg
    have hNonneg : 0 ≤ cuspScale g (n g) := by
      unfold cuspScale
      exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    by_contra! hn
    rw [le_antisymm hn hNonneg] at hg
    norm_num at hg
  have hCusp (a : ℝ) (ha : 0<a) := wp_moving_residual_exhaustion_of_original_good_event
    T AC Cuts MI D M Native FF hs03 hCY hG Q n hc hp hStrong a ha (hMatch a ha) (hTail a ha) (hGeometry a ha)
  have h := wp_moving_residual_cuspidal_law_and_tail_means hG Q n hp hLaw hMean hCusp
  exact ⟨h.1,h.2,fun j=>wp_moving_initial_list_residual hG Q n j (hCount j) (fun a ha=>(hCusp a ha).1),
    wp_moving_first_cuspidal_deficit_tendsto_zero hG Q n hp (fun a ha=>(hCusp a ha).1)⟩

end WP.V5.Stage1.LiteralCutTransplant
