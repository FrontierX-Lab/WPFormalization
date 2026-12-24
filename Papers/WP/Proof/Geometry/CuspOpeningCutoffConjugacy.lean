import Papers.WP.Proof.Geometry.CuspOpeningLipschitzTileEnergy
import Papers.WP.Proof.Geometry.ActualWeakGradient.LocallyLipschitz
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualSaturatedPieceEnergy
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity

/-! The actual cutoff property needed by P.3 is invariant under the
physical Möbius conjugacy of the complete cap quotients. The native
energy, support area, and whole boundary collar use that same map. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)

private theorem mem_upperPlane_open : IsOpen upperPlane :=
  isOpen_lt continuous_const continuous_snd

private theorem locally_lipschitz_moebius_comp_on_upperPlane (A : SL(2,ℝ))
    {F G : Plane → ℝ} (hF : LocallyLipschitzOn upperPlane F)
    (hSame : EqOn G (F ∘ moebiusPlane A) upperPlane) :
    LocallyLipschitzOn upperPlane G := by
  intro p hp
  let m := moebiusPlane A
  have hmP : m p ∈ upperPlane := moebiusPlane_maps_upper A hp
  obtain ⟨D,S,hS,hD⟩ := hF hmP
  rw [mem_upperPlane_open.nhdsWithin_eq hmP] at hS
  have hmC : ContDiffAt ℝ 1 m p :=
    (contDiffOn_moebiusPlane A).contDiffAt (mem_upperPlane_open.mem_nhds hp)
  obtain ⟨E,T,hT,hE⟩ := hmC.exists_lipschitzOnWith
  let U := T ∩ m ⁻¹' S ∩ upperPlane
  have hU : U ∈ 𝓝 p := inter_mem
    (inter_mem hT (hmC.continuousAt.preimage_mem_nhds hS)) (mem_upperPlane_open.mem_nhds hp)
  have hFG : LipschitzOnWith (D*E) (F ∘ m) U :=
    hD.comp (hE.mono (fun _ ha => ha.1.1)) (fun _ ha => ha.1.2)
  refine ⟨D*E,U,nhdsWithin_le_nhds hU,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro q hq r hr
  rw [hSame hq.2,hSame hr.2]
  exact hFG.dist_le_mul (x:=q) hq (y:=r) hr

variable (Γ Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem inverse_opening_conjugacy_projection (e : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (A : SL(2,ℝ))
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A • z))
    (z : ℍ) :
    e.symm (OrbitSurface.projection Δ z) = OrbitSurface.projection Γ (A⁻¹ • z) := by
  apply e.injective
  rw [e.apply_symm_apply,he,smul_inv_smul]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem real_lift_conjugate_eq (e : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (A : SL(2,ℝ))
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A • z))
    (φ : OrbitSurface Γ → ℝ) :
    EqOn (originalRealLift Δ (φ ∘ e.symm)) (originalRealLift Γ φ ∘ moebiusPlane A⁻¹) upperPlane := by
  intro p hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  change originalRealLift Δ (φ ∘ e.symm) (z.re,z.im) =
    originalRealLift Γ φ (moebiusPlane A⁻¹ (z.re,z.im))
  rw [old_opening_plane_lift_projection,moebiusPlane_actual,old_opening_plane_lift_projection]
  exact congrArg φ (inverse_opening_conjugacy_projection Γ Δ e A he z)

/-- Exact change of the whole native weak energy for the real
locally-Lipschitz cutoffs used in the original good-cap screen. -/
theorem opening_cutoff_conjugate_energy
    (e : OrbitSurface Γ ≃ₜ OrbitSurface Δ) (A : SL(2,ℝ))
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A • z))
    (φ : OrbitSurface Γ → ℝ) (hφ : LocallyLipschitzOn upperPlane (originalRealLift Γ φ)) :
    LocallyLipschitzOn upperPlane (originalRealLift Δ (φ ∘ e.symm)) ∧
      weakEnergy Δ (fun q => (φ (e.symm q):ℂ)) = weakEnergy Γ (fun q => (φ q:ℂ)) := by
  let F := originalRealLift Γ φ
  let ψ := φ ∘ e.symm
  let G := originalRealLift Δ ψ
  let fx (p : Plane) := ((lineDeriv ℝ F p (1,0):ℝ):ℂ)
  let fy (p : Plane) := ((lineDeriv ℝ F p (0,1):ℝ):ℂ)
  let gx (p : Plane) := ((lineDeriv ℝ G p (1,0):ℝ):ℂ)
  let gy (p : Plane) := ((lineDeriv ℝ G p (0,1):ℝ):ℂ)
  let S := OrbitSurface.fundamentalDomain Γ
  let T := (fun z : ℍ => A • z) '' S
  have hEq : EqOn G (F ∘ moebiusPlane A⁻¹) upperPlane := real_lift_conjugate_eq Γ Δ e A he φ
  have hG : LocallyLipschitzOn upperPlane G := locally_lipschitz_moebius_comp_on_upperPlane A⁻¹ hφ hEq
  have hwF : IsWeakGradient Γ (fun q => (φ q:ℂ)) fx fy :=
    weakGradientOn_congr_function mem_upperPlane_open.measurableSet
      (old_opening_plane_lift_eq_weak_planeLift Γ φ)
      (weakGradientOn_of_locallyLipschitzOn mem_upperPlane_open hφ)
  have hwG : IsWeakGradient Δ (fun q => (ψ q:ℂ)) gx gy :=
    weakGradientOn_congr_function mem_upperPlane_open.measurableSet
      (old_opening_plane_lift_eq_weak_planeLift Δ ψ)
      (weakGradientOn_of_locallyLipschitzOn mem_upperPlane_open hG)
  have hS : MeasurableSet S := OrbitSurface.measurable_fundamentalDomain Γ
  have hT : MeasurableSet T :=
    (Homeomorph.smul A).measurableEmbedding.measurableSet_image.mpr hS
  have hInj : InjOn (OrbitSurface.projection Δ) T := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ hzw
    apply congrArg (fun q : ℍ => A • q)
    apply OrbitSurface.injOn_fundamentalDomain Γ hz hw
    exact e.injective ((he z).trans (hzw.trans (he w).symm))
  have hImage : OrbitSurface.projection Δ '' T = univ := by
    apply subset_antisymm (subset_univ _)
    intro p _
    have hS' : e.symm p ∈ OrbitSurface.projection Γ '' S := by
      rw [OrbitSurface.image_fundamentalDomain]; trivial
    obtain ⟨z,hz,heq⟩ := hS'
    exact ⟨A • z,⟨z,hz,rfl⟩,(he z).symm.trans (by rw [heq,e.apply_symm_apply])⟩
  have hInv (γ : Δ) (z : ℍ) : G ((γ • z).re,(γ • z).im) = G (z.re,z.im) := by
    simp only [G,old_opening_plane_lift_projection,OrbitSurface.projection_smul]
  have hm := actual_whole_weak_density_aemeasurable Δ (fun q => (ψ q:ℂ)) gx gy hwG
  have hDeck := opening_line_energy_density_deck_invariant Δ G hInv
    (ae_differentiableAt_of_locallyLipschitzOn_open mem_upperPlane_open hG)
  have hSat := actual_injective_lintegral_eq_saturated_FD Δ T hT hInj
    (openingLineEnergyDensity G) hm hDeck
  rw [hImage,preimage_univ,indicator_univ] at hSat
  have hPiece : (∫⁻ z in T, openingLineEnergyDensity G z) =
      ∫⁻ z in S, openingLineEnergyDensity F z := by
    apply actual_moebius_line_cutoff_piece_energy F G
      (ae_differentiableAt_of_locallyLipschitzOn_open mem_upperPlane_open hφ)
      A mem_upperPlane_open S hS (fun z _ => z.im_pos)
    exact hEq.symm.mono inter_subset_left
  refine ⟨hG,?_⟩
  change weakEnergy Δ (fun q => (ψ q:ℂ)) = weakEnergy Γ (fun q => (φ q:ℂ))
  rw [weakEnergy_eq_gradientEnergy Δ hwG,weakEnergy_eq_gradientEnergy Γ hwF]
  exact hSat.symm.trans hPiece

/-- A good actual opened cap admits the real cutoff on the finite-area
core, with the original support and energy budgets and a plateau at the
entire true boundary. The carrier and all measures are fixed first. -/
def HasOpeningCutoff (K : Set (OrbitSurface Γ)) (a E : ℝ≥0∞) : Prop :=
  ∃ φ : OrbitSurface Γ → ℝ,
    Continuous φ ∧ LocallyLipschitzOn upperPlane (originalRealLift Γ φ) ∧
    (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
    (∃ W : Set (OrbitSurface Γ), IsOpen W ∧ frontier K ⊆ W ∧ EqOn φ 1 W) ∧
    OrbitSurface.area Γ (K ∩ Function.support φ) ≤ a ∧
    weakEnergy Γ (fun q => (φ q:ℂ)) ≤ E

theorem has_opening_cutoff_conjugate
    (e : OrbitSurface Γ ≃ₜ OrbitSurface Δ) (A : SL(2,ℝ))
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A • z))
    (hMP : MeasurePreserving e (OrbitSurface.area Γ) (OrbitSurface.area Δ))
    (K : Set (OrbitSurface Γ)) (hK : MeasurableSet K) (a E : ℝ≥0∞)
    (h : HasOpeningCutoff Γ K a E) : HasOpeningCutoff Δ (e '' K) a E := by
  obtain ⟨φ,hCont,hLip,hR,hW,hArea,hEn⟩ := h
  let ψ := φ ∘ e.symm
  obtain ⟨hψ,hEnergy⟩ := opening_cutoff_conjugate_energy Γ Δ e A he φ hLip
  refine ⟨ψ,hCont.comp e.symm.continuous,hψ,fun q => hR (e.symm q),?_,?_,hEnergy.trans_le hEn⟩
  · obtain ⟨W,hW,hFront,hOne⟩ := hW
    refine ⟨e '' W,e.isOpenMap _ hW,?_,?_⟩
    · rw [←e.image_frontier]
      exact image_mono hFront
    · rintro _ ⟨q,hq,rfl⟩
      change φ (e.symm (e q)) = 1
      rw [e.symm_apply_apply]
      exact hOne hq
  · let S := K ∩ Function.support φ
    have hS : MeasurableSet S := hK.inter (measurableSet_eq_fun hCont.measurable measurable_const).compl
    have hI : e '' S = (e '' K) ∩ Function.support ψ := by
      ext p
      constructor
      · rintro ⟨q,⟨hq,hneq⟩,rfl⟩
        refine ⟨⟨q,hq,rfl⟩,?_⟩
        change φ (e.symm (e q)) ≠ 0
        simpa only [e.symm_apply_apply, Function.mem_support] using hneq
      · rintro ⟨⟨q,hq,rfl⟩,hneq⟩
        refine ⟨q,⟨hq,?_⟩,rfl⟩
        change φ (e.symm (e q)) ≠ 0 at hneq
        simpa only [e.symm_apply_apply, Function.mem_support] using hneq
    have hm := e.measurableEmbedding.measurableSet_image.mpr hS
    rw [←hI,←hMP.measure_preimage hm.nullMeasurableSet,Set.preimage_image_eq _ e.injective]
    exact hArea

theorem has_opening_cutoff_conjugate_iff
    (e : OrbitSurface Γ ≃ₜ OrbitSurface Δ) (A : SL(2,ℝ))
    (he : ∀ z : ℍ, e (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (A • z))
    (hMP : MeasurePreserving e (OrbitSurface.area Γ) (OrbitSurface.area Δ))
    (K : Set (OrbitSurface Γ)) (hK : MeasurableSet K) (a E : ℝ≥0∞) :
    HasOpeningCutoff Δ (e '' K) a E ↔ HasOpeningCutoff Γ K a E := by
  constructor
  · intro h
    have hInv := MeasurePreserving.symm e.toMeasurableEquiv hMP
    have heI := inverse_opening_conjugacy_projection Γ Δ e A he
    have hImage := e.measurableEmbedding.measurableSet_image.mpr hK
    have hh := has_opening_cutoff_conjugate Δ Γ e.symm A⁻¹ heI hInv (e '' K) hImage a E h
    refine (show e.symm '' (e '' K) = K by rw [image_image]; simp) ▸ hh
  · exact has_opening_cutoff_conjugate Γ Δ e A he hMP K hK a E

end WP.V5.CuspOpening
