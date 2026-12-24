import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedPhysicalEstimates

/-! The actual retained gap is measurable from the same physical
threshold counts already needed by Appendix K.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant

open WP WP.External WP.RandomGeometry WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PrimitiveTransport WP.V5.Local.CoreSL
open WP.V5.Critical.DisjointPants WP.V5.Stage1.FixedEnergy WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open Filter Set MeasureTheory ProbabilityTheory Real Asymptotics
open scoped _root_.Topology NNReal

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Positive superlevels of the largest original retained deficit are the
nonempty physical threshold-count events, including actual endpoint atoms. -/
theorem retained_pants_deficit_superlevel_iff_count_pos {g n : ℕ}
    {X : G.Moduli g n (fun _=>0)} (C : Finset (H.Primitive g n X))
    (t : ℝ) (ht : 0<t) :
    t ≤ retainedPantsPhysicalDeficit H C ↔ 0 < retainedPantsPhysicalCount H C t := by
  classical
  let q : ℝ≥0 := ⟨t,ht.le⟩
  let a (γ : H.Primitive g n X) := 1/4-modelEnergy (H.length γ)
  let f (γ : H.Primitive g n X) := Real.toNNReal (a γ)
  have hq : (⊥:ℝ≥0)<q := ht
  have hC (x : ℝ) : q≤Real.toNNReal x ↔ t≤x := by
    rw [←NNReal.coe_le_coe,Real.coe_toNNReal']
    change t ≤ max x 0 ↔ t≤x
    exact le_max_iff.trans (or_iff_left ht.not_ge)
  change t≤((C.sup f:ℝ≥0):ℝ) ↔ 0<(C.filter (fun γ => t≤a γ)).card
  rw [show t=(q:ℝ) from rfl,NNReal.coe_le_coe,Finset.le_sup_iff hq,Finset.card_pos]
  constructor
  · rintro ⟨γ,hγ,hT⟩
    exact ⟨γ,Finset.mem_filter.mpr ⟨hγ,(hC _).mp hT⟩⟩
  · rintro ⟨γ,hγ⟩
    exact ⟨γ,(Finset.mem_filter.mp hγ).1,(hC _).mpr (Finset.mem_filter.mp hγ).2⟩

/-- The supremum on one source is measurable from its retained finite
threshold counts in [b,1/4), even when the catalogue is empty. -/
theorem measurable_retained_pants_deficit_from_physical_counts {g n : ℕ}
    (C : (X : G.Moduli g n (fun _=>0)) → Finset (H.Primitive g n X))
    (b : ℝ) (hbq : b<1/4)
    (hThreshold : ∀ X, ∀ γ∈C X, b≤1/4-modelEnergy (H.length γ))
    (hCounts : ∀ t∈Ico b (1/4:ℝ), Measurable (fun X => retainedPantsPhysicalCount H (C X) t)) :
    Measurable (fun X => retainedPantsPhysicalDeficit H (C X)) := by
  classical
  apply measurable_of_Ici
  intro t
  change MeasurableSet {X | t≤retainedPantsPhysicalDeficit H (C X)}
  by_cases ht : 0<t
  · by_cases htq : t<1/4
    · let a := max t b
      have ha : 0<a := ht.trans_le (le_max_left _ _)
      have haI : a∈Ico b (1/4:ℝ) := ⟨le_max_right _ _, max_lt htq hbq⟩
      have hEq : {X | t≤retainedPantsPhysicalDeficit H (C X)} =
          {X | 0<retainedPantsPhysicalCount H (C X) a} := by
        ext X
        simp only [mem_ofPred_eq,retained_pants_deficit_superlevel_iff_count_pos (C X) t ht]
        simp only [retainedPantsPhysicalCount,Finset.card_pos]
        constructor
        · rintro ⟨γ,hγ⟩
          obtain ⟨hMem,hVal⟩ := Finset.mem_filter.mp hγ
          exact ⟨γ,Finset.mem_filter.mpr ⟨hMem,max_le hVal (hThreshold X γ hMem)⟩⟩
        · rintro ⟨γ,hγ⟩
          obtain ⟨hMem,hVal⟩ := Finset.mem_filter.mp hγ
          exact ⟨γ,Finset.mem_filter.mpr ⟨hMem,(le_max_left _ _).trans hVal⟩⟩
      rw [hEq]
      exact measurableSet_lt measurable_const (hCounts a haI)
    · have hNone : {X | t≤retainedPantsPhysicalDeficit H (C X)} = ∅ := by
        ext X
        simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false,
          retained_pants_deficit_superlevel_iff_count_pos (C X) t ht]
        intro hp
        obtain ⟨γ,hγ⟩ := Finset.card_pos.mp hp
        have hVal := (Finset.mem_filter.mp hγ).2
        have hPos := (actual_model_energy_range ⟨H.length γ,H.length_pos γ⟩).1
        linarith only [le_of_not_gt htq,hVal,hPos]
      rw [hNone]
      exact MeasurableSet.empty
  · have hAll : {X | t≤retainedPantsPhysicalDeficit H (C X)} = univ := by
      apply eq_univ_of_forall
      intro X
      exact (le_of_not_gt ht).trans (NNReal.coe_nonneg _)
    rw [hAll]
    exact MeasurableSet.univ

/-- The original cutoff geometry and the measurable physical counts imply
measurability of the actual retained maximum on the WP spaces. -/
theorem original_retained_window_deficit_measurable {A : AmbientRealization H}
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hGood : OriginalRetainedPantsGeometry T AC Cuts W n C)
    (hCatalogue : OriginalRetainedWindowCatalogue T n C) :
    ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalDeficit H (C g X)) := by
  unfold OriginalRetainedPantsGeometry at hGood
  unfold OriginalRetainedWindowCatalogue at hCatalogue
  have h := hc.pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at h
  filter_upwards [hGood,hCatalogue,eventually_ge_atTop (2:ℕ),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with g hGood hCatalogue hg hsmall
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  exact measurable_retained_pants_deficit_from_physical_counts (C g) ((cuspScale g (n g))^2) hsmall
    (fun X γ hγ => (hGood hs X γ hγ).1) (fun t ht => (hCatalogue t ht).1)

/-- The original logarithmic and superlinear actual gap moments, variance
and relative-mean concentration, using only the marked catalogue and
original relative expectation of discarded cuffs. -/
theorem wp_moving_large_gap_moments_of_actual_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _=>0)) → Finset (H.Primitive g (n g) X))
    (hGood : OriginalRetainedPantsGeometry T AC Cuts W n C)
    (L₀ : ℕ → ℝ) (A₀ ρ : ℝ) (hA₀ : 0≤A₀) (hρ : 0<ρ) (hρ' : ρ<1/2)
    (hL : ∀ᶠ g : ℕ in atTop, 0≤L₀ g ∧ L₀ g≤A₀/(g:ℝ)^ρ)
    (hCatalog : OriginalRetainedWindowCatalogue T n C)
    (hDiscard : OriginalRetainedWindowDiscard n C L₀) :
    let E (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let M (g : ℕ) := ∫ X,E g X ∂wpProbability G g (n g)
    let c (g : ℕ) := cuspScale g (n g)
    let K₂ := edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^2)
    (∃ E₀ : ℝ, 0<E₀ ∧ ∀ᶠ g : ℕ in atTop,
      |M g-edgeIntensityConstant*(c g)^2*log (1/(c g)^2)|≤E₀*(c g)^2) ∧
    (∀ p : ℝ, 1<p → Tendsto (fun g =>
      (∫ X,(E g X)^p ∂wpProbability G g (n g))/(c g)^2) atTop
      (𝓝 (edgeIntensityConstant*(∫ y in Ici (0:ℝ), (edgeProfile y)^p)))) ∧
    (0<K₂ ∧ Tendsto (fun g => variance (E g) (wpProbability G g (n g))/(K₂*(c g)^2)) atTop (𝓝 1) ∧
      ∀ ε : ℝ, 0<ε → Tendsto (fun g =>
        (wpProbability G g (n g)).real {X | ε≤|E g X/M g|}) atTop (𝓝 0)) := by
  exact wp_moving_large_gap_moments_of_expected_discard A B W D T AC Cuts MI FF hs03 hG Q S R b FS BG J PC n hc hclog C
    (original_retained_window_deficit_measurable T AC Cuts W n hc C hGood hCatalog)
    hGood L₀ A₀ ρ hA₀ hρ hρ' hL hCatalog hDiscard

end WP.V5.Stage1.LiteralCutTransplant
