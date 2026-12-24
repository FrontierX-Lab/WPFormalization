import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualCenteredCaps
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea
import Papers.WP.Proof.Geometry.ActualFiniteCutLocalChambers
import Papers.WP.Proof.Geometry.ActualWeakGradient.LocallyLipschitz
import Papers.WP.Proof.Geometry.CuspOpeningLipschitzTileEnergy
import Papers.WP.Proof.Geometry.ActualWeakGradient.SeparatedTrialEnergy
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualSaturatedPieceEnergy
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity

/-! Transplant the original opened cutoff from the complete subgroup
quotient of its actual cap back to the ambient finite-area surface.
The complement is filled by one, so its P.2 trial vanishes there. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.DenseGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ)

local notation "Γ" => pieceGroup Δ F z
local notation "U" => componentOrbitImage Δ F z
local notation "V" => ambientComponentImage Δ F z
local notation "C" => cutComponent Δ F z

/-- The actual cap cutoff read through the canonical interior isomorphism.
The value one on the complement gives the original zero-extended trial. -/
def openedCapAmbientCutoff (φ : OrbitSurface Γ → ℝ) (q : OrbitSurface Δ) : ℝ := by
  classical
  exact if hq : q ∈ V then φ ((componentOrbitHomeomorph Δ F z).symm ⟨q,hq⟩).val else 1

theorem opened_cap_ambient_cutoff_on_component (φ : OrbitSurface Γ → ℝ) (x : ℍ) (hx : x ∈ C) :
    openedCapAmbientCutoff Δ F z φ (OrbitSurface.projection Δ x) =
      φ (OrbitSurface.projection Γ x) := by
  let e := componentOrbitHomeomorph Δ F z
  let w : U := ⟨OrbitSurface.projection Γ x,⟨x,hx,rfl⟩⟩
  have he : e w = ⟨OrbitSurface.projection Δ x,⟨x,hx,rfl⟩⟩ := Subtype.ext
    (componentOrbitHomeomorph_project Δ F z x hx)
  unfold openedCapAmbientCutoff
  rw [dite_eq_left (show OrbitSurface.projection Δ x ∈ V from ⟨x,hx,rfl⟩)]
  change φ (e.symm ⟨_,_⟩).val = _
  rw [←he,e.symm_apply_apply]

theorem opened_cap_ambient_cutoff_eq_one_outside (φ : OrbitSurface Γ → ℝ)
    {q : OrbitSurface Δ} (hq : q ∉ V) : openedCapAmbientCutoff Δ F z φ q = 1 := by
  unfold openedCapAmbientCutoff
  rw [dite_eq_right hq]

theorem opened_cap_ambient_cutoff_range (φ : OrbitSurface Γ → ℝ)
    (hφ : ∀ q, φ q ∈ Icc (0:ℝ) 1) :
    ∀ q, openedCapAmbientCutoff Δ F z φ q ∈ Icc (0:ℝ) 1 := by
  intro q
  by_cases hq : q ∈ V
  · obtain ⟨x,hx,rfl⟩ := hq
    rw [opened_cap_ambient_cutoff_on_component Δ F z φ x hx]
    exact hφ _
  · rw [opened_cap_ambient_cutoff_eq_one_outside Δ F z φ hq]
    exact ⟨zero_le_one,le_rfl⟩

theorem opened_cap_ambient_cutoff_eq_one_on_collar (φ : OrbitSurface Γ → ℝ)
    (W : Set (OrbitSurface Δ))
    (hCollar : ∀ x ∈ C, OrbitSurface.projection Δ x ∈ W → φ (OrbitSurface.projection Γ x) = 1) :
    EqOn (openedCapAmbientCutoff Δ F z φ) 1 W := by
  intro q hqW
  by_cases hq : q ∈ V
  · obtain ⟨x,hx,rfl⟩ := hq
    exact (opened_cap_ambient_cutoff_on_component Δ F z φ x hx).trans (hCollar x hx hqW)
  · exact opened_cap_ambient_cutoff_eq_one_outside Δ F z φ hq

/-- The unit value on an actual waist neighborhood gives a continuous
cutoff on the original surface, including all genuine boundary points. -/
theorem continuous_opened_cap_ambient_cutoff (φ : OrbitSurface Γ → ℝ) (hφ : Continuous φ)
    (W : Set (OrbitSurface Δ)) (hW : IsOpen W) (hFront : frontier V ⊆ W)
    (hCollar : ∀ x ∈ C, OrbitSurface.projection Δ x ∈ W → φ (OrbitSurface.projection Γ x) = 1) :
    Continuous (openedCapAmbientCutoff Δ F z φ) := by
  let f := openedCapAmbientCutoff Δ F z φ
  have hV := ambientComponentImage_open Δ F z
  have hC : ContinuousOn f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun q : V => f q.val)
    have hEq : (fun q : V => f q.val) =
        fun q : V => φ ((componentOrbitHomeomorph Δ F z).symm q).val := by
      ext q
      dsimp only [f,openedCapAmbientCutoff]
      rw [dite_eq_left q.property]
    rw [hEq]
    exact hφ.comp (continuous_subtype_val.comp (componentOrbitHomeomorph Δ F z).symm.continuous)
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q ∈ V
  · exact hC.continuousAt (hV.mem_nhds hq)
  · by_cases hqC : q ∈ closure V
    · have hqW : q ∈ W := hFront ⟨hqC,by simpa only [hV.interior_eq] using hq⟩
      exact continuousAt_const.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hW.mem_nhds hqW)
        (opened_cap_ambient_cutoff_eq_one_on_collar Δ F z φ W hCollar))
    · have hMem : (closure V)ᶜ ∈ 𝓝 q := isClosed_closure.isOpen_compl.mem_nhds hqC
      have hN : ∀ᶠ q' in 𝓝 q, f q' = 1 := Filter.mem_of_superset hMem fun q' hq' =>
        opened_cap_ambient_cutoff_eq_one_outside Δ F z φ (fun hz => hq' (subset_closure hz))
      exact continuousAt_const.congr_of_eventuallyEq hN

/-- Exact support-area preservation on the real opened cap interior. -/
theorem opened_cap_ambient_cutoff_support_area (φ : OrbitSurface Γ → ℝ)
    (hφ : Continuous φ) :
    OrbitSurface.area Δ (V ∩ Function.support (openedCapAmbientCutoff Δ F z φ)) =
      OrbitSurface.area Γ (U ∩ Function.support φ) := by
  let R := U ∩ Function.support φ
  have hR : MeasurableSet R := (componentOrbitImage_open Δ F z).measurableSet.inter
    (measurableSet_eq_fun hφ.measurable measurable_const).compl
  have hEq : ambientMap Δ F z '' R =
      V ∩ Function.support (openedCapAmbientCutoff Δ F z φ) := by
    ext q
    constructor
    · rintro ⟨_,⟨⟨x,hx,rfl⟩,hφx⟩,rfl⟩
      rw [ambientMap_project]
      exact ⟨⟨x,hx,rfl⟩,fun h => hφx ((opened_cap_ambient_cutoff_on_component Δ F z φ x hx).symm.trans h)⟩
    · rintro ⟨⟨x,hx,rfl⟩,hφx⟩
      exact ⟨OrbitSurface.projection Γ x,⟨⟨x,hx,rfl⟩,fun h => hφx
        ((opened_cap_ambient_cutoff_on_component Δ F z φ x hx).trans h)⟩,ambientMap_project Δ F z x⟩
  rw [←hEq]
  exact ambientMap_area_image Δ F z R hR inter_subset_left

private theorem opened_cap_ambient_trial_on_component (φ : OrbitSurface Γ → ℝ)
    (x : ℍ) (hx : x ∈ C) :
    capTrialValue V (openedCapAmbientCutoff Δ F z φ) (OrbitSurface.projection Δ x) =
      1-φ (OrbitSurface.projection Γ x) := by
  rw [capTrialValue,indicator_of_mem (show OrbitSurface.projection Δ x ∈ V from ⟨x,hx,rfl⟩),
    opened_cap_ambient_cutoff_on_component Δ F z φ x hx]

private theorem opened_cap_ambient_trial_eq_zero_on_exterior (φ : OrbitSurface Γ → ℝ)
    (W : Set (OrbitSurface Δ))
    (hCollar : ∀ x ∈ C, OrbitSurface.projection Δ x ∈ W → φ (OrbitSurface.projection Γ x) = 1) :
    EqOn (capTrialValue V (openedCapAmbientCutoff Δ F z φ)) 0 (W ∪ (closure V)ᶜ) := by
  intro q hq
  by_cases hv : q ∈ V
  · have hqW : q ∈ W := hq.resolve_right (fun h => h (subset_closure hv))
    rw [capTrialValue,indicator_of_mem hv,opened_cap_ambient_cutoff_eq_one_on_collar Δ F z φ W hCollar hqW]
    change (1:ℝ)-1=0
    exact sub_self 1
  · exact indicator_of_notMem hv _

private theorem opened_cap_ambient_lift_eq_on_deck_patch (hz : z ∈ cutOpen Δ F)
    (φ : OrbitSurface Γ → ℝ) (δ : Δ) :
    let P := (δ : SL(2,ℝ))
    let Ω := framedOpenSet P⁻¹ (planeInterior (pieceDomain Δ F z))
    EqOn
      (originalRealLift Δ (capTrialValue V (openedCapAmbientCutoff Δ F z φ)))
      (fun p => 1-originalRealLift Γ φ (moebiusPlane P p)) Ω := by
  dsimp only
  let P := (δ : SL(2,ℝ))
  intro p hp
  let x : ℍ := ⟨⟨p.1,p.2⟩,hp.1⟩
  have hx : (δ • x) ∈ C := by
    have hm : moebiusPlane P (x.re,x.im) ∈ planeInterior (pieceDomain Δ F z) := by
      change moebiusPlane (δ : SL(2,ℝ)) p ∈ planeInterior (pieceDomain Δ F z)
      simpa only [Set.mem_preimage,inv_inv] using hp.2
    rw [moebiusPlane_actual] at hm
    obtain ⟨_,h⟩ := hm
    rwa [pieceDomain_interior_eq_component Δ F z hz] at h
  change originalRealLift Δ _ (x.re,x.im) =
    1-originalRealLift Γ φ (moebiusPlane P (x.re,x.im))
  rw [old_opening_plane_lift_projection,moebiusPlane_actual,old_opening_plane_lift_projection]
  rw [←OrbitSurface.projection_smul Δ δ x]
  exact opened_cap_ambient_trial_on_component Δ F z φ (δ • x) hx

/-- The literal cap trial is locally Lipschitz in the parent upper
plane coordinates. Inside the cap one actual deck frame suffices.
Along and outside its waist it vanishes on an open neighborhood. -/
theorem opened_cap_ambient_trial_locallyLipschitz (hz : z ∈ cutOpen Δ F)
    (φ : OrbitSurface Γ → ℝ) (hφ : LocallyLipschitzOn upperPlane (originalRealLift Γ φ))
    (W : Set (OrbitSurface Δ)) (hW : IsOpen W) (hFront : frontier V ⊆ W)
    (hCollar : ∀ x ∈ C, OrbitSurface.projection Δ x ∈ W → φ (OrbitSurface.projection Γ x) = 1) :
    LocallyLipschitzOn upperPlane
      (originalRealLift Δ (capTrialValue V (openedCapAmbientCutoff Δ F z φ))) := by
  let u := capTrialValue V (openedCapAmbientCutoff Δ F z φ)
  let f := originalRealLift Δ u
  let g := originalRealLift Γ φ
  have hU : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  intro p hp
  let x : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  by_cases hx : OrbitSurface.projection Δ x ∈ V
  · obtain ⟨y,hy,hyx⟩ := hx
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp hyx.symm
    let P := (δ : SL(2,ℝ))
    let m := moebiusPlane P
    let Ω := framedOpenSet P⁻¹ (planeInterior (pieceDomain Δ F z))
    have hΩ : IsOpen Ω := isOpen_framedOpenSet P⁻¹ (planeInterior_isOpen _)
    have hpΩ : p ∈ Ω := by
      refine ⟨hp,?_⟩
      change moebiusPlane P⁻¹⁻¹ (x.re,x.im) ∈ planeInterior (pieceDomain Δ F z)
      rw [inv_inv,moebiusPlane_actual]
      exact ⟨(P • x).im_pos,by
        rw [pieceDomain_interior_eq_component Δ F z hz]
        exact hδ.symm ▸ hy⟩
    have hmU : m p ∈ upperPlane := moebiusPlane_maps_upper _ hp
    obtain ⟨D,S,hS,hL⟩ := hφ hmU
    rw [hU.nhdsWithin_eq hmU] at hS
    have hmC : ContDiffAt ℝ 1 m p :=
      (contDiffOn_moebiusPlane P).contDiffAt (hU.mem_nhds hp)
    obtain ⟨E,T,hT,hM⟩ := hmC.exists_lipschitzOnWith
    let K := T ∩ m ⁻¹' S ∩ Ω
    have hK : K ∈ 𝓝 p := inter_mem
      (inter_mem hT (hmC.continuousAt.preimage_mem_nhds hS)) (hΩ.mem_nhds hpΩ)
    have hv : LipschitzOnWith (D*E) (g ∘ m) K :=
      hL.comp (hM.mono (fun _ h => h.1.1)) (fun _ h => h.1.2)
    have hEq := opened_cap_ambient_lift_eq_on_deck_patch Δ F z hz φ δ
    refine ⟨D*E,K,nhdsWithin_le_nhds hK,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro a ha b hb
    change dist (f a) (f b) ≤ _
    have ha' : f a = 1-g (m a) := hEq ha.2
    have hb' : f b = 1-g (m b) := hEq hb.2
    rw [ha',hb']
    have he : dist (1-g (m a)) (1-g (m b)) = dist (g (m a)) (g (m b)) := by
      rw [Real.dist_eq,Real.dist_eq]
      rw [show 1-g (m a)-(1-g (m b)) = -(g (m a)-g (m b)) by ring,abs_neg]
    rw [he]
    exact hv.dist_le_mul (x:=a) ha (y:=b) hb
  · let E := W ∪ (closure V)ᶜ
    have hE : IsOpen E := hW.union isClosed_closure.isOpen_compl
    have hxE : OrbitSurface.projection Δ x ∈ E := by
      by_cases hC : OrbitSurface.projection Δ x ∈ closure V
      · exact Or.inl (hFront ⟨hC,by simpa only [(ambientComponentImage_open Δ F z).interior_eq] using hx⟩)
      · exact Or.inr hC
    let Q := actualQuotientOpenLift Δ E
    have hQ : IsOpen Q := planeInterior_isOpen _
    have hpQ : p ∈ Q := by
      refine ⟨hp,?_⟩
      rw [(hE.preimage (OrbitSurface.continuous_projection Δ)).interior_eq]
      exact hxE
    have hZero (q : Plane) (hq : q ∈ Q) : f q = 0 := by
      obtain ⟨hq₀,hqE⟩ := hq
      let w : ℍ := ⟨⟨q.1,q.2⟩,hq₀⟩
      change originalRealLift Δ u (w.re,w.im) = 0
      rw [old_opening_plane_lift_projection]
      have hw : w ∈ OrbitSurface.projection Δ ⁻¹' E := interior_subset hqE
      exact opened_cap_ambient_trial_eq_zero_on_exterior Δ F z φ W hCollar hw
    refine ⟨0,Q,nhdsWithin_le_nhds (hQ.mem_nhds hpQ),LipschitzOnWith.of_dist_le_mul ?_⟩
    intro a ha b hb
    change dist (f a) (f b) ≤ _
    simp only [hZero a ha,hZero b hb,dist_self,NNReal.coe_zero,zero_mul,le_refl]

/-- The literal original ambient trial has a genuine weak gradient.
Its energy equals the retained intrinsic integral, once each point
of the genuine cap is counted through the same quotient transversal. -/
theorem opened_cap_ambient_trial_weak_energy (hz : z ∈ cutOpen Δ F)
    (φ : OrbitSurface Γ → ℝ) (hφ : LocallyLipschitzOn upperPlane (originalRealLift Γ φ))
    (W : Set (OrbitSurface Δ)) (hW : IsOpen W) (hFront : frontier V ⊆ W)
    (hCollar : ∀ x ∈ C, OrbitSurface.projection Δ x ∈ W → φ (OrbitSurface.projection Γ x) = 1) :
    let u := capTrial V (openedCapAmbientCutoff Δ F z φ)
    let f := originalRealLift Γ φ
    ∃ gx gy : Plane → ℂ, IsWeakGradient Δ u gx gy ∧
      gradientEnergy Δ gx gy =
        ∫⁻ x in OrbitSurface.fundamentalDomain Γ ∩ C, openingLineEnergyDensity f x ∧
      capWeakEnergy Δ V gx gy ≤ weakEnergy Γ (fun q => (φ q:ℂ)) := by
  let φA := openedCapAmbientCutoff Δ F z φ
  let u := capTrialValue V φA
  let f := originalRealLift Γ φ
  let v := originalRealLift Δ u
  let gx (p : Plane) := ((lineDeriv ℝ v p (1,0):ℝ):ℂ)
  let gy (p : Plane) := ((lineDeriv ℝ v p (0,1):ℝ):ℂ)
  let fx (p : Plane) := ((lineDeriv ℝ f p (1,0):ℝ):ℂ)
  let fy (p : Plane) := ((lineDeriv ℝ f p (0,1):ℝ):ℂ)
  have hU : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hLocal : LocallyLipschitzOn upperPlane v :=
    opened_cap_ambient_trial_locallyLipschitz Δ F z hz φ hφ W hW hFront hCollar
  have hv : IsWeakGradient Δ (capTrial V φA) gx gy :=
    weakGradientOn_congr_function hU.measurableSet
      (old_opening_plane_lift_eq_weak_planeLift Δ u)
      (weakGradientOn_of_locallyLipschitzOn hU hLocal)
  have hf : IsWeakGradient Γ (fun q => (φ q:ℂ)) fx fy :=
    weakGradientOn_congr_function hU.measurableSet
      (old_opening_plane_lift_eq_weak_planeLift Γ φ)
      (weakGradientOn_of_locallyLipschitzOn hU hφ)
  let D := OrbitSurface.fundamentalDomain Γ ∩ C
  have hD : MeasurableSet D := (OrbitSurface.measurable_fundamentalDomain Γ).inter
    (cutComponent_open Δ F z).measurableSet
  have hInj : InjOn (OrbitSurface.projection Δ) D := by
    intro x hx y hy hxy
    exact OrbitSurface.injOn_fundamentalDomain Γ hx.1 hy.1
      ((component_projection_eq_iff Δ F z x y hx.2 hy.2).mpr hxy)
  have hImage : OrbitSurface.projection Δ '' D = V := by
    apply subset_antisymm
    · exact image_mono inter_subset_right
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨γ,hγ,_⟩ := OrbitSurface.fundamentalDomain_existsUnique Γ x
      have hγC : γ • x ∈ C := pieceComponent_invariant Δ F z γ x hx
      exact ⟨γ • x,⟨hγ,hγC⟩,OrbitSurface.projection_smul Δ ⟨γ,pieceGroup_le Δ F z γ.property⟩ x⟩
  have hInv (γ : Δ) (x : ℍ) : v ((γ • x).re,(γ • x).im) = v (x.re,x.im) := by
    simp only [v,old_opening_plane_lift_projection,OrbitSurface.projection_smul]
  have hμ : AEMeasurable (openingLineEnergyDensity v) volume :=
    actual_whole_weak_density_aemeasurable Δ (capTrial V φA) gx gy hv
  have hInvariant := opening_line_energy_density_deck_invariant Δ v hInv
    (ae_differentiableAt_of_locallyLipschitzOn_open hU hLocal)
  have hSat := actual_injective_lintegral_eq_saturated_FD Δ D hD hInj
    (openingLineEnergyDensity v) hμ hInvariant
  rw [hImage] at hSat
  have hSupport : tsupport (capTrial V φA) ⊆ V :=
    capTrial_support_subset (ambientComponentImage_open Δ F z) hW hFront
      (fun q hq => opened_cap_ambient_cutoff_eq_one_on_collar Δ F z φ W hCollar hq.2)
  have hZero := actual_weak_gradient_zero_off_support Δ hv
  have hFull : (∫⁻ x in OrbitSurface.fundamentalDomain Δ,
      (OrbitSurface.projection Δ ⁻¹' V).indicator (openingLineEnergyDensity v) x) = gradientEnergy Δ gx gy := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hZero] with x hx
    change (OrbitSurface.projection Δ ⁻¹' V).indicator (openingLineEnergyDensity v) x =
      openingLineEnergyDensity v x
    by_cases hS : x ∈ OrbitSurface.projection Δ ⁻¹' V
    · exact indicator_of_mem hS _
    · have h := hx (fun hh => hS (hSupport hh))
      have hρ : openingLineEnergyDensity v x = 0 := by
        change ENNReal.ofReal (x.im^2 * (‖gx (x.re,x.im)‖^2 + ‖gy (x.re,x.im)‖^2)) = 0
        simp only [h.1,h.2,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,ENNReal.ofReal_zero]
      rw [indicator_of_notMem hS,hρ]
  rw [hFull] at hSat
  let Ω := planeInterior (pieceDomain Δ F z)
  have hΩ : IsOpen Ω := planeInterior_isOpen _
  have hSame : EqOn v (fun p => 1-f p) Ω := by
    rintro p ⟨hp,hpC⟩
    let x : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
    have hx : x ∈ C := by
      change x ∈ interior (pieceDomain Δ F z) at hpC
      rwa [pieceDomain_interior_eq_component Δ F z hz] at hpC
    change originalRealLift Δ u (x.re,x.im) = 1-originalRealLift Γ φ (x.re,x.im)
    rw [old_opening_plane_lift_projection,old_opening_plane_lift_projection]
    exact opened_cap_ambient_trial_on_component Δ F z φ x hx
  have hOldDiff := upperHalfPlane_ae_of_plane_ae (ae_differentiableAt_of_locallyLipschitzOn_open hU hφ)
  have hTransfer : (∫⁻ x in D, openingLineEnergyDensity v x) =
      ∫⁻ x in D, openingLineEnergyDensity f x := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hD,ae_restrict_of_ae hOldDiff] with x hx hdx
    let p : Plane := (x.re,x.im)
    have hp : p ∈ Ω := ⟨x.im_pos,by rw [pieceDomain_interior_eq_component Δ F z hz]; exact hx.2⟩
    have he := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hp) hSame
    have hdf : DifferentiableAt ℝ f p := hdx x.im_pos
    have hder := (hdf.hasFDerivAt.const_sub (1:ℝ)).congr_of_eventuallyEq he
    have hd (a : Plane) : lineDeriv ℝ v p a = -lineDeriv ℝ f p a := by
      rw [hder.differentiableAt.lineDeriv_eq_fderiv,hder.fderiv,hdf.lineDeriv_eq_fderiv]
      simp
    change ENNReal.ofReal (x.im^2 * (‖((lineDeriv ℝ v p (1,0):ℝ):ℂ)‖^2 +
      ‖((lineDeriv ℝ v p (0,1):ℝ):ℂ)‖^2)) =
      ENNReal.ofReal (x.im^2 * (‖((lineDeriv ℝ f p (1,0):ℝ):ℂ)‖^2 +
      ‖((lineDeriv ℝ f p (0,1):ℝ):ℂ)‖^2))
    simp only [hd,Complex.ofReal_neg,norm_neg]
  have hExact : gradientEnergy Δ gx gy = ∫⁻ x in D, openingLineEnergyDensity f x :=
    hSat.symm.trans hTransfer
  refine ⟨gx,gy,hv,hExact,?_⟩
  have hLocalLe : capWeakEnergy Δ V gx gy ≤ gradientEnergy Δ gx gy :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  rw [weakEnergy_eq_gradientEnergy Γ hf]
  exact hLocalLe.trans (hExact.trans_le (lintegral_mono_set inter_subset_left))

/-- The intrinsic plateau near the entire output waist yields the
ambient collar used in P.2. The closure of each cap copy is handled in
its one native frame. Local finiteness of the genuine cut chambers
allows all copies to be put together without a compact-support assumption. -/
theorem exists_opened_cap_ambient_collar (hz : z ∈ cutOpen Δ F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (φ : OrbitSurface Γ → ℝ) (T : Set (OrbitSurface Γ)) (hT : IsOpen T)
    (hB : ∀ x ∈ frontier (pieceDomain Δ F z), OrbitSurface.projection Γ x ∈ T)
    (hOne : EqOn φ 1 T) :
    ∃ W : Set (OrbitSurface Δ), IsOpen W ∧ frontier V ⊆ W ∧
      ∀ x ∈ C, OrbitSurface.projection Δ x ∈ W → φ (OrbitSurface.projection Γ x) = 1 := by
  let bad : Set (OrbitSurface Δ) := {q | openedCapAmbientCutoff Δ F z φ q ≠ 1}
  let Y (i : ActualCutComponent Δ F) := i.val ∩ OrbitSurface.projection Δ ⁻¹' bad
  have hBad : bad ⊆ V := fun q hq => by
    by_contra hn
    exact hq (opened_cap_ambient_cutoff_eq_one_outside Δ F z φ hn)
  have hCover : (⋃ i, Y i) = OrbitSurface.projection Δ ⁻¹' bad := by
    apply subset_antisymm (iUnion_subset fun i => inter_subset_right)
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hBad hx
    obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp hyx.symm
    have hxC : x ∈ cutOpen Δ F := (cutOpen_invariant Δ F γ x).mp
      (hγ.symm ▸ cutComponent_subset Δ F z hy)
    let i : ActualCutComponent Δ F := ⟨cutComponent Δ F x,⟨x,hxC,rfl⟩⟩
    exact mem_iUnion.mpr ⟨i,mem_cutComponent Δ F x hxC,hx⟩
  have hLocal : LocallyFinite Y := (closedCutComponents_locallyFinite Δ F hs hd).subset
    (fun _ => inter_subset_left.trans subset_closure)
  have hClosedCopy (i : ActualCutComponent Δ F) : closure (Y i) ⊆ OrbitSurface.projection Δ ⁻¹' V := by
    intro p hp
    obtain ⟨q,hqi,hqb⟩ := (show (closure (Y i)).Nonempty from ⟨p,hp⟩).of_closure
    obtain ⟨y,hy,hyq⟩ := hBad hqb
    obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Δ y q).mp hyq
    obtain ⟨b,hb,hbi⟩ := i.property
    have hImage : (fun x : ℍ => γ • x) '' C = i.val := by
      rw [image_cutComponent Δ F γ z hz]
      have hq : q ∈ cutComponent Δ F (γ • z) :=
        hγ ▸ image_cutComponent_subset Δ F γ z hz ⟨y,hy,rfl⟩
      rw [cutComponent_eq_of_mem Δ F (γ • z) q hq,hbi,
        cutComponent_eq_of_mem Δ F b q (hbi ▸ hqi)]
    have hpI : p ∈ i.val := by
      by_contra hpI
      have hClosure : closure i.val = (fun x : ℍ => γ • x) '' pieceDomain Δ F z := by
        rw [←hImage]
        exact ((Homeomorph.smul (γ : SL(2,ℝ))).image_closure C).symm
      obtain ⟨x,hx,hxp⟩ := hClosure ▸ closure_mono inter_subset_left hp
      have hxF : x ∈ frontier (pieceDomain Δ F z) := by
        refine ⟨subset_closure hx,?_⟩
        rw [pieceDomain_interior_eq_component Δ F z hz]
        intro hh
        apply hpI
        rw [←hImage,←hxp]
        exact mem_image_of_mem _ hh
      let E := (fun w : ℍ => OrbitSurface.projection Γ (γ⁻¹ • w)) ⁻¹' T
      have hE : IsOpen E := hT.preimage
        ((OrbitSurface.continuous_projection Γ).comp (continuous_const_smul γ⁻¹))
      have hpE : p ∈ E := by
        change OrbitSurface.projection Γ (γ⁻¹ • p) ∈ T
        rw [←hxp,inv_smul_smul]
        exact hB x hxF
      obtain ⟨w,hwE,hwY⟩ := mem_closure_iff.mp hp E hE hpE
      obtain ⟨v,hv,rfl⟩ := hImage.symm ▸ hwY.1
      have hφ : φ (OrbitSurface.projection Γ v) = 1 := by
        apply hOne
        change OrbitSurface.projection Γ (γ⁻¹ • (γ • v)) ∈ T at hwE
        rwa [inv_smul_smul] at hwE
      have hbn : openedCapAmbientCutoff Δ F z φ (OrbitSurface.projection Δ (γ • v)) ≠ 1 := hwY.2
      rw [OrbitSurface.projection_smul,opened_cap_ambient_cutoff_on_component Δ F z φ v hv] at hbn
      exact hbn hφ
    obtain ⟨v,hv,rfl⟩ := hImage.symm ▸ hpI
    exact ⟨v,hv,(OrbitSurface.projection_smul Δ γ v).symm⟩
  have hUp : closure (OrbitSurface.projection Δ ⁻¹' bad) ⊆ OrbitSurface.projection Δ ⁻¹' V := by
    rw [←hCover,hLocal.closure_iUnion]
    exact iUnion_subset hClosedCopy
  have hDown : closure bad ⊆ V := by
    intro q hq
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective Δ q
    apply hUp
    have ho := (OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap
    have hEq := ho.preimage_closure_eq_closure_preimage (OrbitSurface.continuous_projection Δ) bad
    rw [←hEq]
    exact hq
  refine ⟨(closure bad)ᶜ, isClosed_closure.isOpen_compl,?_,?_⟩
  · intro q hq hqB
    exact hq.2 ((ambientComponentImage_open Δ F z).interior_eq.symm ▸ hDown hqB)
  · intro x hx hxW
    by_contra h
    exact hxW (subset_closure (show OrbitSurface.projection Δ x ∈ bad from fun h' =>
      h ((opened_cap_ambient_cutoff_on_component Δ F z φ x hx).symm.trans h')))

end WP.V5.DenseGeometry
