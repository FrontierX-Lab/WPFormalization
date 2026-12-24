import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndCutoffBandBounds
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelNesting
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalOrdinaryGreenNesting

/-! The original three cutouts and the fixed retained transition have
one exact cyclic model, with both nested graph cutoffs canonically read
in that model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- Each actual end has its original embedded graph reference and its
same measurable compact transition for both auxiliary localizers. -/
structure ActualOriginalEndReferenceGeometry (s : ℝ≥0) (j : Fin 3) (V : Set ℍ)
    (J : OrbitSurface (sourceGroup s) → ℝ) (L : ActualOriginalEndCutoffLevels) where
  profiles : ActualOriginalEndCutoffProfiles s j V J L
  area : ActualCyclicAreaData (actualOriginalEndModel s j) (actualOriginalEndPoint s j)
    (actualOriginalEndActive s j)
  openEnd : IsOpen V
  saturates : OrbitSurface.projection (actualOriginalEndModel s j) ⁻¹'
    (OrbitSurface.projection (actualOriginalEndModel s j) '' V) = V
  fibres : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup s) x =
    OrbitSurface.projection (sourceGroup s) y →
    OrbitSurface.projection (actualOriginalEndModel s j) x = OrbitSurface.projection (actualOriginalEndModel s j) y
  continuousObserver : Continuous (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V J)
  boundedObserver : ∀ q, |actualCyclicCutoff _ _ (actual_original_end_model_le s j) V J q| ≤ 1
  referenceKappa : ActualEndReferenceCutoff _ _ (actual_original_end_model_le s j) V
    (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V profiles.kappa)
  referenceOuter : ActualEndReferenceCutoff _ _ (actual_original_end_model_le s j) V
    (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V profiles.outer)
  outerOne : ∀ q ∈ tsupport (fun x => (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V
      profiles.kappa x : ℂ)), actualCyclicCutoff _ _ (actual_original_end_model_le s j) V profiles.outer q = 1
  nestedValues : ∀ q,
    actualCyclicCutoff _ _ (actual_original_end_model_le s j) V profiles.outer q *
      (actualCyclicCutoff _ _ (actual_original_end_model_le s j) V profiles.kappa q *
        actualCyclicCutoff _ _ (actual_original_end_model_le s j) V J q) =
      actualCyclicCutoff _ _ (actual_original_end_model_le s j) V J q
  bandInside : MapsTo (actualOriginalEndPoint s j) (Icc L.kappaInner L.outerOuter ×ˢ Icc 0 1) V

set_option maxHeartbeats 2200000 in
-- The complete cyclic end and both cutoffs retain the same embedded original region.
/-- The chosen original complete slice produces the actual closed
reference cutoff data and a compact common physical transition. -/
theorem exists_actual_original_end_reference_geometry
    (s : ℝ≥0) (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ActualCompleteGreenWindowSlice s A B e m A₁ B₁ A₂ B₂)
    (hB : 0 < B) (hBA : B < A) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (hAB₁ : A < B₁) (hB₁A₁ : B₁ < A₁) (hA₁B₂ : A₁ < B₂) (hB₂A₂ : B₂ < A₂) :
    Nonempty (ActualOriginalEndReferenceGeometry s j (actualPositiveGreenEndRegion s P.markedRegion j)
      (P.ends j) (actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂)) := by
  let H := actualOriginalEndModel s j
  let G := sourceGroup s
  let hHG := actual_original_end_model_le s j
  let V := actualPositiveGreenEndRegion s P.markedRegion j
  let p := actualOriginalEndPoint s j
  let U := actualOriginalEndActive s j
  let L := actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂
  obtain ⟨Q⟩ := exists_actual_original_end_cutoff_profiles s A B e m A₁ B₁ A₂ B₂ P j
  obtain ⟨U₀⟩ := exists_actual_original_end_cyclic_area s j
  obtain ⟨hO,hL,hIK,hK,hKO,hX⟩ :=
    actual_original_end_cutoff_level_order j A B e m A₁ B₁ A₂ B₂ hB hBA he hem hm hAB₁ hB₁A₁ hA₁B₂ hB₂A₂
  let γ := actualPositiveGreenEndGenerator s j
  have hSat' (d : H) (x : ℍ) : d • x ∈ V ↔ x ∈ V := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp
      (show (d : SL(2, ℝ)) ∈ Subgroup.zpowers (γ : SL(2, ℝ)) from d.property)
    let q : Subgroup.zpowers γ := ⟨γ ^ n,Subgroup.zpow_mem_zpowers γ n⟩
    have h := P.saturation j q x
    have he : (((q : G) : SL(2, ℝ))) = d := (map_zpow G.subtype γ n).trans hn
    change (((q : G) : SL(2, ℝ)) • x ∈ V ↔ x ∈ V) at h
    rw [he] at h
    exact h
  have hFibre' (x : ℍ) (hx : x ∈ V) (y : ℍ) (hy : y ∈ V)
      (h : OrbitSurface.projection G x = OrbitSurface.projection G y) : ∃ d : H, d • x = y := by
    obtain ⟨d,hd⟩ := P.fibres j x hx y hy h
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp d.property
    have he : (γ : SL(2, ℝ)) ^ n = ((d : G) : SL(2, ℝ)) :=
      (map_zpow G.subtype γ n).symm.trans (congrArg G.subtype hn)
    exact ⟨⟨((d : G) : SL(2, ℝ)),Subgroup.mem_zpowers_iff.mpr ⟨n,he⟩⟩,hd⟩
  obtain ⟨hSat,hFib⟩ := actual_cyclic_end_embedding_facts hHG V hSat' hFibre'
  have hJ := actual_original_cutoff_abs_le_one_of_radial_readout U₀ hHG V hSat (P.ends j)
    (P.supportEnd j) j L.observerInner L.observerOuter Q.observerReadout
  have hκ := actual_original_cutoff_abs_le_one_of_radial_readout U₀ hHG V hSat Q.kappa
    Q.supportKappa j L.kappaInner L.kappaOuter Q.kappaReadout
  have hχ := actual_original_cutoff_abs_le_one_of_radial_readout U₀ hHG V hSat Q.outer
    Q.supportOuter j L.outerInner L.outerOuter Q.outerReadout
  have hA : 0 < L.kappaInner := hO.trans (hL.trans hIK)
  have hC : 0 < L.outerInner := hA.trans (hK.trans hKO)
  let κ := actualOriginalEndAreaCutoff j L.kappaInner L.kappaOuter
  let X := actualOriginalEndAreaCutoff j L.outerInner L.outerOuter
  obtain ⟨_,hκL,hκU,_,_⟩ := actual_original_end_area_cutoff_profile j L.kappaInner L.kappaOuter hA hK
  obtain ⟨_,hXL,hXU,_,_⟩ := actual_original_end_area_cutoff_profile j L.outerInner L.outerOuter hC hX
  obtain ⟨hCont,hBdd,hκRef,hχRef,hOne,hNest⟩ := actual_cyclic_model_nesting U₀ hHG V
    (P.openEnd j) hSat' hFibre' (P.ends j) Q.kappa Q.outer (P.smoothEnds j)
    Q.smoothKappa Q.smoothOuter hJ hκ hχ (P.supportEnd j) Q.supportKappa Q.supportOuter
    Q.kappaOne Q.outerOne κ X L.kappaInner L.kappaOuter L.outerInner L.outerOuter
    hA hC hκL hκU hXL hXU Q.kappaReadout Q.outerReadout
  have hWorld := actual_cyclic_world_support hHG V (P.openEnd j) hSat' hFibre'
    Q.outer Q.supportOuter
  have hChart : ContinuousOn p (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    U₀.chartContinuous.mono (prod_mono U₀.activeContainsPositive subset_rfl)
  have hIn := actual_cyclic_band_subset_of_outer_world_cutoff V Q.outer hWorld p L.outerOuter
    L.kappaInner (hC.trans hX) hA hChart (fun a ha t => by
      rw [Q.outerReadout (a,t) (U₀.activeContainsPositive ha.1)]
      exact (actual_original_end_area_cutoff_pos j hC hX ha.1 ha.2).ne')
  exact ⟨⟨Q,U₀,P.openEnd j,hSat,hFib,hCont,hBdd,hκRef,hχRef,hOne,hNest,hIn⟩⟩

end WP.V5.Spectral.SchulzeExact
