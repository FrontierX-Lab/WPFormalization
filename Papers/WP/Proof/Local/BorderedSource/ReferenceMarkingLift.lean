import Papers.WP.Proof.Topology.PlaneIsotopyFromLocalIdentity
import Papers.WP.Proof.Geometry.HyperbolicLiftVariation
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! Lift a homeomorphism of the true cofinite reference quotient with a
fixed open germ, and identify its action on the true deck group. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface Γ
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
local notation "Target" => WP.Geometry.HyperbolicModel.OrbitSurface Λ
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Λ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem exists_deck_map_of_quotient_homeomorph
    (h : Old ≃ₜ Target) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ z, π₁ (F z) = h (π₀ z)) :
    ∃ e : Γ →* Λ, ∀ a : Γ, ∀ z : ℍ, F (a • z) = e a • F z := by
  have hD (a : Γ) : ∃ b : Λ, F (a • UpperHalfPlane.I) = b • F UpperHalfPlane.I := by
    have hπ : π₁ (F UpperHalfPlane.I) = π₁ (F (a • UpperHalfPlane.I)) := by
      rw [hF,hF]
      exact congrArg h (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Γ a _).symm
    obtain ⟨b,hb⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Λ _ _).mp hπ
    exact ⟨b,hb.symm⟩
  choose e he using hD
  have hAll (a : Γ) (z : ℍ) : F (a • z) = e a • F z := by
    have hComp : π₁ ∘ (fun z : ℍ => F (a • z)) = π₁ ∘ (fun z : ℍ => e a • F z) := by
      funext z
      change π₁ (F (a • z)) = π₁ (e a • F z)
      rw [hF,WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Γ a,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Λ (e a),hF]
    have h := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Λ).eq_of_comp_eq
      (F.continuous.comp (isometry_smul ℍ (a : SL(2, ℝ))).continuous)
      ((isometry_smul ℍ ((e a : Λ) : SL(2, ℝ))).continuous.comp F.continuous)
      hComp UpperHalfPlane.I (he a)
    exact congrFun h z
  refine ⟨{
    toFun := e
    map_one' := ?_
    map_mul' := ?_ },hAll⟩
  · apply IsCancelSMul.right_cancel _ _ (F UpperHalfPlane.I)
    rw [←hAll,one_smul,one_smul]
  · intro a b
    apply IsCancelSMul.right_cancel _ _ (F UpperHalfPlane.I)
    calc
      e (a*b) • F UpperHalfPlane.I = F ((a*b) • UpperHalfPlane.I) := (hAll _ _).symm
      _ = F (a • (b • UpperHalfPlane.I)) := congrArg F (mul_smul a b _)
      _ = e a • F (b • UpperHalfPlane.I) := hAll _ _
      _ = (e a * e b) • F UpperHalfPlane.I := by rw [hAll b,mul_smul]

/-- Lift an actual quotient homeomorphism between different free discrete
matrix groups to the common plane and its literal deck-group equivalence. -/
theorem original_SL_quotients_homeomorph_lift
    (h : Old ≃ₜ Target) (x y : ℍ) (hxy : π₁ y = h (π₀ x)) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Λ), F x = y ∧
      (∀ z, π₁ (F z) = h (π₀ z)) ∧ (∀ (a : Γ) z, F (a • z) = e a • F z) := by
  let c₀ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Γ
  let c₁ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Λ
  let p : C(ℍ,Old) := ⟨π₀,c₀.continuous⟩
  let q : C(ℍ,Target) := ⟨π₁,c₁.continuous⟩
  let H : C(Old,Target) := ⟨h,h.continuous⟩
  let H' : C(Target,Old) := ⟨h.symm,h.symm.continuous⟩
  have hyx : π₀ x = h.symm (π₁ y) := by rw [hxy,h.symm_apply_apply]
  obtain ⟨F,⟨hFx,hF⟩,_⟩ := c₁.existsUnique_continuousMap_lifts (H.comp p) x y hxy
  obtain ⟨G,⟨hGy,hG⟩,_⟩ := c₀.existsUnique_continuousMap_lifts (H'.comp q) y x hyx
  have hFπ (z : ℍ) : π₁ (F z) = h (π₀ z) := congrFun hF z
  have hGπ (z : ℍ) : π₀ (G z) = h.symm (π₁ z) := congrFun hG z
  have hFG : F ∘ G = id := by
    have hP : π₁ ∘ (F ∘ G) = π₁ ∘ id := by
      funext z
      change π₁ (F (G z)) = π₁ z
      rw [hFπ,hGπ,h.apply_symm_apply]
    have hAt : F (G y) = y := by rw [hGy,hFx]
    exact c₁.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id hP y hAt
  have hGF : G ∘ F = id := by
    have hP : π₀ ∘ (G ∘ F) = π₀ ∘ id := by
      funext z
      change π₀ (G (F z)) = π₀ z
      rw [hGπ,hFπ,h.symm_apply_apply]
    have hAt : G (F x) = x := by rw [hFx,hGy]
    exact c₀.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id hP x hAt
  let f : ℍ ≃ₜ ℍ := {
    toFun := F
    invFun := G
    left_inv := congrFun hGF
    right_inv := congrFun hFG
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }
  obtain ⟨d,hd⟩ := exists_deck_map_of_quotient_homeomorph Γ Λ h f hFπ
  obtain ⟨e,he⟩ := exists_deck_map_of_quotient_homeomorph Λ Γ h.symm f.symm hGπ
  have hED (a : Γ) : e (d a) = a := by
    apply IsCancelSMul.right_cancel _ _ (f.symm (f x))
    rw [←he,←hd,f.symm_apply_apply,f.symm_apply_apply]
  have hDE (a : Λ) : d (e a) = a := by
    apply IsCancelSMul.right_cancel _ _ (f (f.symm y))
    rw [←hd,←he,f.apply_symm_apply,f.apply_symm_apply]
  let A : Γ ≃* Λ := MulEquiv.ofBijective d ⟨Function.LeftInverse.injective hED,
    fun a => ⟨e a,hDE a⟩⟩
  exact ⟨f,A,hFx,hFπ,hd⟩

/-- Agreement on a common original upstairs chart fixes the lift's germ,
even when the two quotients have different groups. -/
theorem original_SL_quotients_homeomorph_lift_of_common_local_id
    (h : Old ≃ₜ Target) (x : ℍ) (hx : ∀ᶠ z in 𝓝 x, π₁ z = h (π₀ z)) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Λ), F x = x ∧ (∀ᶠ y in 𝓝 x, F y = y) ∧
      (∀ z, π₁ (F z) = h (π₀ z)) ∧ (∀ (a : Γ) z, F (a • z) = e a • F z) := by
  obtain ⟨F,e,hFx,hFπ,hA⟩ := original_SL_quotients_homeomorph_lift Γ Λ h x x
    (Filter.EventuallyEq.eq_of_nhds hx)
  let cov := WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Λ
  obtain ⟨U,hU,hxU,hInj⟩ := cov.isLocalHomeomorph.isLocallyInjective x
  have hU' := hU.mem_nhds hxU
  have hF_U : ∀ᶠ z in 𝓝 x, F z ∈ U := F.continuous.continuousAt.eventually (hFx.symm ▸ hU')
  have hNear : ∀ᶠ z in 𝓝 x, F z = z := by
    filter_upwards [hU',hF_U,hx] with z hz hFz hhz
    exact hInj hFz hz ((hFπ z).trans hhz.symm)
  exact ⟨F,e,hFx,hNear,hFπ,hA⟩

/-- The identity germ downstairs fixes the normalized lift's germ. The
deck automorphism can subsequently be tested on the original peripheral words. -/
theorem original_SL_quotient_homeomorph_lift_of_local_id
    (h : Old ≃ₜ Old) (x : ℍ) (hx : ∀ᶠ y in 𝓝 (π₀ x), h y = y) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : MulAut Γ), F x = x ∧ (∀ᶠ y in 𝓝 x, F y = y) ∧
      (∀ z, π₀ (F z) = h (π₀ z)) ∧ (∀ (a : Γ) z, F (a • z) = e a • F z) := by
  let cov := WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Γ
  apply original_SL_quotients_homeomorph_lift_of_common_local_id Γ Γ h x
  filter_upwards [cov.continuous.continuousAt.eventually hx] with z hz
  exact hz.symm

/-- A genuine quotient homeomorphism agreeing on a common upstairs chart
induces an oriented plane marking between the two literal PSL groups. -/
theorem original_PSL_quotients_homeomorph_lift_of_common_local_id
    (R T : SurfaceGroup) (l : SL2Lift (Deck R)) (m : SL2Lift (Deck T))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (h : OrbitSurface R ≃ₜ OrbitSurface T) (x : ℍ)
    (hx : ∀ᶠ z in 𝓝 x, projection T z = h (projection R z)) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Deck R ≃* Deck T),
      (∀ z, projection T (F z) = h (projection R z)) ∧
      IsotopicToIdentity F ∧ (∀ (a : Deck R) z, F ((a : PSL2) • z) = (e a : PSL2) • F z) := by
  let E := liftHomeomorph R l
  let D := liftHomeomorph T m
  let h₀ := E.trans (h.trans D.symm)
  have hx₀ : ∀ᶠ z in 𝓝 x, WP.Geometry.HyperbolicModel.OrbitSurface.projection m.group z =
      h₀ (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) := by
    filter_upwards [hx] with z hz
    apply D.injective
    change projection T z = D (D.symm (h (projection R z)))
    rwa [D.apply_symm_apply]
  obtain ⟨F,A,_,hNear,hP,hA⟩ :=
    original_SL_quotients_homeomorph_lift_of_common_local_id l.group m.group h₀ x hx₀
  let e := l.equivalence.symm.trans (A.trans m.equivalence)
  refine ⟨F,e,?_,WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq F x hNear,?_⟩
  · intro z
    have he := congrArg D (hP z)
    change projection T (F z) = D (D.symm (h (projection R z))) at he
    rwa [D.apply_symm_apply] at he
  · intro a z
    let a₀ := l.equivalence.symm a
    have hInput : (a : PSL2) • z = (a₀ : SL(2, ℝ)) • z := by
      simpa only [a₀,MulEquiv.apply_symm_apply] using lift_action R l a₀ z
    change F ((a : PSL2) • z) = (m.equivalence (A a₀) : PSL2) • F z
    rw [hInput,lift_action T m]
    exact hA a₀ z

/-- Normalized lift on the same original PSL reference deck group, with an
actual isotopy through plane homeomorphisms supplied by its fixed germ. -/
theorem original_reference_homeomorph_lift_of_local_id
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (h : OrbitSurface R ≃ₜ OrbitSurface R) (x : ℍ)
    (hx : ∀ᶠ y in 𝓝 (projection R x), h y = y) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R)),
      (∀ z, projection R (F z) = h (projection R z)) ∧
      IsotopicToIdentity F ∧ (∀ (a : Deck R) z, F ((a : PSL2) • z) = (e a : PSL2) • F z) := by
  apply original_PSL_quotients_homeomorph_lift_of_common_local_id R R l l h x
  filter_upwards [(continuous_projection R).continuousAt.eventually hx] with z hz
  exact hz.symm

end WP.V5.Local.BorderedSource
