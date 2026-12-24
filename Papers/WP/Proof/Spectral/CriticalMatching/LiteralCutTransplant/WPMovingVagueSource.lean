import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueMatching
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetSource
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedModel
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingTailRetention
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingBinFirstDiscard

/-! The original moving spectral process and its upper-tail means, with
only the still-open original geometric retention/source conditions visible. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.HeckeScalarProof
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

/-- The full literal vague Poisson clause and all upper-tail means of
Theorem 16.1, on the actual same WP spectrum. The closed-tail retained
first moment follows from the bounded-bin data. The remaining geometric
obligations are the finite-bin losses and original funnel isolation in
(K.11)–(K.12). -/
theorem wp_moving_actual_vague_and_tail_means_of_original_geometry
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (hGeometry : ∀ (a : ℝ), 0 < a → ∀ η > 0, ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.ambient.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A.ambient X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)))

    (hBins : ∀ (d : ℕ) (a₀ : ℝ) (ha₀ : 0<a₀) (a b : Fin d→ℝ) (hMin : ∀ i,a₀≤a i),
      (∀ i,a i<b i) →
      DisjointWindows EdgeDeficit (fun i => movingDeficitWindow (a i) (b i) (ha₀.trans_le (hMin i))) →
      ∃ Good : ∀ g, G.Moduli g (n g) (fun _=>0) → Fin d→ℕ,
      (∀ᶠ g in atTop, Measurable (Good g)) ∧
      (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _=>0),
        ∃ γ : (Σ i : Fin d,Fin (Good g X i)) → H.Primitive g (n g) X,
          Function.Injective γ ∧
          (∀ p : Σ i : Fin d,Fin (Good g X i),
            a p.1 ≤ waistProfile (H.length (γ p))/(cuspScale g (n g))^2 ∧
              waistProfile (H.length (γ p))/(cuspScale g (n g))^2 < b p.1) ∧
          (∀ p, ∃ U : Finset (Fin (n g)), H.planarSide (γ p) = some U ∧ U.card = 2) ∧
          (∀ p q, p ≠ q → T.disjoint (γ p) (γ q))) ∧
      ∀ α : Fin d→ℕ, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        let c := cuspScale g (n g)
        ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
          let i := (movingBinSlot α j).1
          Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c))-
          ∏ i,(Good g X i).descFactorial (α i):ℕ):ℝ≥0∞) ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
    ∀ a : ℝ, 0 < a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
      ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) := by
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hMean (a : ℝ) (ha : 0 < a) := actual_source_moving_count_mean G H A B W D hG Q S R b FS BG J PC n hc hPos hLog a ha
  refine ⟨?_,?_⟩
  · apply wp_actual_moving_edge_vague_from_model_and_prefixes hG Q n hPos
    · intro a ha
      have hJ := moving_edge_full_model_count_eventually_integrable T MI n hc hPos hLog a ha
      exact ((hMean a ha).1.and hJ).mono (fun _ h => (h.1.sub h.2).abs)
    · intro a ha
      obtain ⟨Good,hMeas,hGood,hDiscard⟩ := moving_edge_retained_closed_tail_of_bin_discards T MI n hc hPos hLog a ha
        (fun upper hUpper => by
          have hDis : DisjointWindows EdgeDeficit (fun _ : Fin 1 => movingDeficitWindow a upper ha) :=
            fun i j hij => (hij (Subsingleton.elim i j)).elim
          obtain ⟨C,hM,hC,hLoss⟩ := hBins 1 a ha (fun _ => a) (fun _ => upper)
            (fun _ => le_rfl) (fun _ => hUpper) hDis
          have hD := moving_edge_first_bin_discard_of_mixed_loss T n hc hPos a ha (fun _ => a)
            (fun _ => upper) (fun _ => le_rfl) (fun _ => hUpper) C hLoss 0
          refine ⟨fun g X => C g X 0,hM.mono (fun _ hm => (measurable_pi_apply 0).comp hm),?_,hD⟩
          filter_upwards [hC] with g hg
          intro X
          obtain ⟨γ,hγ,hWindow,hCusp,hCut⟩ := hg X
          let slot (i : Fin (C g X 0)) : Σ j : Fin 1,Fin (C g X j) := ⟨0,i⟩
          have hSlot : Function.Injective slot := fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
          exact ⟨γ ∘ slot,hγ.comp hSlot,fun i => (hWindow (slot i)).1,
            fun i => hCusp (slot i),fun i j hij => hCut (slot i) (slot j) (hSlot.ne hij)⟩)
      exact wp_moving_count_L1_of_original_discard_and_good_event A B W D T AC Cuts MI FF hs03
        hG Q S R b FS BG J PC n hc hclog a ha Good hMeas hGood hDiscard (hGeometry a ha)
    · intro d a b ha hab hdis
      have ha₀ : ∃ a₀ : ℝ,0<a₀ ∧ ∀ i,a₀≤a i := by
        by_cases hd : d=0
        · subst d
          exact ⟨1,one_pos,fun i => i.elim0⟩
        · let i₀ : Fin d := ⟨0,Nat.pos_of_ne_zero hd⟩
          have hUniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀,Finset.mem_univ _⟩
          obtain ⟨i,_,hLe⟩ := Finset.exists_min_image Finset.univ a hUniv
          exact ⟨a i,ha i,fun k => hLe k (Finset.mem_univ _)⟩
      obtain ⟨a₀,ha₀,haMin⟩ := ha₀
      obtain ⟨Good,hMeas,hGeom,hLoss⟩ := hBins d a₀ ha₀ a b haMin hab hdis
      have hDiscard := moving_edge_first_bin_discard_of_mixed_loss T n hc hPos a₀ ha₀ a b haMin hab Good hLoss
      exact wp_moving_model_mixed_poisson_of_retained_tuple_loss T MI n hc hPos hLog
        d a₀ ha₀ a b haMin hab Good hMeas hGeom hDiscard hLoss
  · intro a ha
    apply (hMean a ha).2.congr'
    filter_upwards [hPos,eventually_ge_atTop (2:ℕ)] with g hcg hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    simp_rw [movingSourceDeficitPoint_upper_tail hG Q g (n g) hs hcg a]

end WP.V5.Stage1.LiteralCutTransplant
