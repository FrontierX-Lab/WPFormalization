import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndCyclicArea
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteGreenWindowSlice
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalRadialProfiles

/-! The original selected partition and both supplementary cutoffs all
use the same exact radial area coordinate on each marked physical end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.UniformCusps

/-- The original signed marked cutoff uses signed area, and the ordinary
width-one cutoffs use the inverse of the same positive radial area. -/
def actualOriginalEndAreaCutoff (j : Fin 3) (l u a : ℝ) : ℝ :=
  Fin.lastCases (physicalEndExteriorCutoff (-u) (-l) (-a))
    (fun _ => reciprocalHeightExteriorCutoff u⁻¹ l⁻¹ a) j

/-- Radial transition levels for the three chosen original cutoffs. -/
structure ActualOriginalEndCutoffLevels where
  observerInner : ℝ
  observerOuter : ℝ
  kappaInner : ℝ
  kappaOuter : ℝ
  outerInner : ℝ
  outerOuter : ℝ

/-- The retained physical band runs from `kappaInner` to `outerOuter`.
All levels are in the same increasing signed or reciprocal area coordinate. -/
def actualOriginalEndCutoffLevels (j : Fin 3) (A B e m A₁ B₁ A₂ B₂ : ℝ) :
    ActualOriginalEndCutoffLevels :=
  Fin.lastCases ⟨B,A,B₁,A₁,B₂,A₂⟩ (fun _ =>
    ⟨(uniformHeight e)⁻¹,(uniformHeight m)⁻¹,
      (uniformHeight (5 / 32))⁻¹,(uniformHeight (3 / 16))⁻¹,
      (uniformHeight (13 / 64))⁻¹,(uniformHeight (7 / 32))⁻¹⟩) j

/-- The true common area profile is smooth with the stated two
plateaus and with its actual derivative in the retained band. -/
theorem actual_original_end_area_cutoff_profile (j : Fin 3) (l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    let f := actualOriginalEndAreaCutoff j l u
    ContDiff ℝ ∞ f ∧ (∀ a ≤ l, f a = 1) ∧ (∀ a ≥ u, f a = 0) ∧
      tsupport (deriv f) ⊆ Icc l u ∧ HasCompactSupport (deriv f) := by
  dsimp only
  induction j using Fin.lastCases with
  | last =>
    rw [show actualOriginalEndAreaCutoff (Fin.last 2) l u =
      (fun a => physicalEndExteriorCutoff (-u) (-l) (-a)) from
        by
          funext a
          rw [actualOriginalEndAreaCutoff,Fin.lastCases_last]]
    exact actual_signed_area_cutoff_profile u l hlu
  | cast i =>
    have hu := hl.trans hlu
    have h := actual_reciprocal_height_cutoff_profile u⁻¹ l⁻¹ (inv_pos.mpr hu)
      ((inv_lt_inv₀ hu hl).mpr hlu)
    rw [show actualOriginalEndAreaCutoff i.castSucc l u =
      reciprocalHeightExteriorCutoff u⁻¹ l⁻¹ from
      by
        funext a
        rw [actualOriginalEndAreaCutoff,Fin.lastCases_castSucc]]
    simpa only [inv_inv] using h

/-- These are the exact supplementary cutoffs, chosen on the original
quotient already present in the complete moving partition. -/
structure ActualOriginalEndCutoffProfiles (s : ℝ≥0) (j : Fin 3) (V : Set ℍ)
    (J : OrbitSurface (sourceGroup s) → ℝ) (L : ActualOriginalEndCutoffLevels) where
  kappa : OrbitSurface (sourceGroup s) → ℝ
  outer : OrbitSurface (sourceGroup s) → ℝ
  supportKappa : tsupport kappa ⊆ OrbitSurface.projection (sourceGroup s) '' V
  supportOuter : tsupport outer ⊆ OrbitSurface.projection (sourceGroup s) '' V
  smoothKappa : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s)
    (fun q => (kappa q : ℂ))) UpperHalfPlane.upperHalfPlaneSet
  smoothOuter : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s)
    (fun q => (outer q : ℂ))) UpperHalfPlane.upperHalfPlaneSet
  kappaOne : ∀ q ∈ tsupport J, kappa q = 1
  outerOne : ∀ q ∈ tsupport kappa, outer q = 1
  observerReadout : ∀ x : ℝ × ℝ, x.1 ∈ actualOriginalEndActive s j →
    actualGreenEndCutoffLift V J (actualOriginalEndPoint s j x) =
      actualOriginalEndAreaCutoff j L.observerInner L.observerOuter x.1
  kappaReadout : ∀ x : ℝ × ℝ, x.1 ∈ actualOriginalEndActive s j →
    actualGreenEndCutoffLift V kappa (actualOriginalEndPoint s j x) =
      actualOriginalEndAreaCutoff j L.kappaInner L.kappaOuter x.1
  outerReadout : ∀ x : ℝ × ℝ, x.1 ∈ actualOriginalEndActive s j →
    actualGreenEndCutoffLift V outer (actualOriginalEndPoint s j x) =
      actualOriginalEndAreaCutoff j L.outerInner L.outerOuter x.1

private theorem retained_cusp_point_of_pos (a t : ℝ) (ha : 0 < a) :
    UpperHalfPlane.ofComplex (⟨t,a⁻¹⟩ : ℂ) = (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha⟩ : ℍ) :=
  UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr ha)

set_option maxHeartbeats 1600000 in
-- The signed and parabolic models use dependent frames at the same original waist.
/-- Every original cutoff in the chosen partition has its exact common
physical radial readout and the original two nesting support identities. -/
theorem exists_actual_original_end_cutoff_profiles
    (s : ℝ≥0) (A B e m A₁ B₁ A₂ B₂ : ℝ)
    (P : ActualCompleteGreenWindowSlice s A B e m A₁ B₁ A₂ B₂) (j : Fin 3) :
    Nonempty (ActualOriginalEndCutoffProfiles s j (actualPositiveGreenEndRegion s P.markedRegion j)
      (P.ends j) (actualOriginalEndCutoffLevels j A B e m A₁ B₁ A₂ B₂)) := by
  induction j using Fin.lastCases with
  | last =>
    by_cases hs : s = 0
    · subst s
      obtain ⟨Q⟩ := P.nestedMarkedZero rfl
      refine ⟨⟨Q.kappa,Q.outer,Q.supportKappa,Q.supportOuter,Q.smoothKappa,Q.smoothOuter,
        Q.kappaOne,Q.outerOne,?_,?_,?_⟩⟩
      · rintro ⟨a,t⟩ ha
        have ha' : 0 < a := by
          simpa only [actualOriginalEndActive,Fin.lastCases_last,
            ite_true,mem_Ioi] using ha
        simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
          actualOriginalEndAreaCutoff,actualOriginalEndPoint,Fin.lastCases_last,
          literalMarkedMeasuredPoint,dite_eq_right (show ¬ 0 < ((0 : ℝ≥0) : ℝ) by norm_num),
          literal_pinching_world_point_zero _ _ ha',retained_cusp_point_of_pos _ _ ha'] using
            P.markedReadoutZero rfl a t ha'
      · rintro ⟨a,t⟩ ha
        have ha' : 0 < a := by
          simpa only [actualOriginalEndActive,Fin.lastCases_last,
            ite_true,mem_Ioi] using ha
        simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
          actualOriginalEndAreaCutoff,actualOriginalEndPoint,Fin.lastCases_last,
          literalMarkedMeasuredPoint,dite_eq_right (show ¬ 0 < ((0 : ℝ≥0) : ℝ) by norm_num),
          literal_pinching_world_point_zero _ _ ha',retained_cusp_point_of_pos _ _ ha'] using
            Q.kappaReadout (⟨a,ha'⟩,t)
      · rintro ⟨a,t⟩ ha
        have ha' : 0 < a := by
          simpa only [actualOriginalEndActive,Fin.lastCases_last,
            ite_true,mem_Ioi] using ha
        simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
          actualOriginalEndAreaCutoff,actualOriginalEndPoint,Fin.lastCases_last,
          literalMarkedMeasuredPoint,dite_eq_right (show ¬ 0 < ((0 : ℝ≥0) : ℝ) by norm_num),
          literal_pinching_world_point_zero _ _ ha',retained_cusp_point_of_pos _ _ ha'] using
            Q.outerReadout (⟨a,ha'⟩,t)
    · have hp : 0 < s.val := NNReal.coe_pos.mpr (zero_lt_iff.mpr hs)
      obtain ⟨Q⟩ := P.nestedMarkedPositive hp
      have hPoint (x : ℝ × ℝ) : actualOriginalEndPoint s (Fin.last 2) x =
          literalPositivePinchingPoint s.val hp x.1 x.2 := by
        rw [actualOriginalEndPoint,Fin.lastCases_last]
        exact dite_eq_left hp
      refine ⟨⟨Q.kappa,Q.outer,Q.supportKappa,Q.supportOuter,Q.smoothKappa,Q.smoothOuter,
        Q.kappaOne,Q.outerOne,?_,?_,?_⟩⟩
      · rintro ⟨a,t⟩ _
        simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
          actualOriginalEndAreaCutoff,Fin.lastCases_last,hPoint] using
            P.markedReadoutPositive hp a t
      · rintro ⟨a,t⟩ _
        simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
          actualOriginalEndAreaCutoff,Fin.lastCases_last,hPoint] using Q.kappaReadout (a,t)
      · rintro ⟨a,t⟩ _
        simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
          actualOriginalEndAreaCutoff,Fin.lastCases_last,hPoint] using Q.outerReadout (a,t)
  | cast i =>
    obtain ⟨Q⟩ := P.nestedOrdinary i
    rw [show actualPositiveGreenEndRegion s P.markedRegion i.castSucc =
      WP.Geometry.HyperbolicCusps.displacementRegion (originalOrdinaryCuspPrimitive s i).val (1 / 4)
      from by simp only [actualPositiveGreenEndRegion,Fin.lastCases_castSucc]]
    refine ⟨⟨Q.kappa,Q.outer,Q.supportKappa,Q.supportOuter,Q.smoothKappa,Q.smoothOuter,
      Q.kappaOne,Q.outerOne,?_,?_,?_⟩⟩
    · rintro ⟨a,t⟩ ha
      have ha' : 0 < a := by
        simpa only [actualOriginalEndActive,Fin.lastCases_castSucc,mem_Ioi] using ha
      simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
        actualOriginalEndAreaCutoff,actualOriginalEndPoint,Fin.lastCases_castSucc,
        literalOrdinaryMeasuredPoint,retained_cusp_point_of_pos _ _ ha',
        reciprocalHeightExteriorCutoff,ite_eq_left ha',inv_inv,
        UpperHalfPlane.im,UpperHalfPlane.coe_mk] using
          P.ordinaryReadout i (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha'⟩ : ℍ)
    · rintro ⟨a,t⟩ ha
      have ha' : 0 < a := by
        simpa only [actualOriginalEndActive,Fin.lastCases_castSucc,mem_Ioi] using ha
      simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
        actualOriginalEndAreaCutoff,actualOriginalEndPoint,Fin.lastCases_castSucc,
        literalOrdinaryMeasuredPoint,retained_cusp_point_of_pos _ _ ha',
        reciprocalHeightExteriorCutoff,ite_eq_left ha',inv_inv,
        UpperHalfPlane.im,UpperHalfPlane.coe_mk] using
          Q.kappaReadout (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha'⟩ : ℍ)
    · rintro ⟨a,t⟩ ha
      have ha' : 0 < a := by
        simpa only [actualOriginalEndActive,Fin.lastCases_castSucc,mem_Ioi] using ha
      simpa only [actualPositiveGreenEndRegion,actualOriginalEndCutoffLevels,
        actualOriginalEndAreaCutoff,actualOriginalEndPoint,Fin.lastCases_castSucc,
        literalOrdinaryMeasuredPoint,retained_cusp_point_of_pos _ _ ha',
        reciprocalHeightExteriorCutoff,ite_eq_left ha',inv_inv,
        UpperHalfPlane.im,UpperHalfPlane.coe_mk] using
          Q.outerReadout (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha'⟩ : ℍ)

end WP.V5.Spectral.SchulzeExact
