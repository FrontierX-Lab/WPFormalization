import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalIsometryTransport
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Stage1.IsometricTransplant
open Set Filter WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedQuotientTransport
open scoped UpperHalfPlane MatrixGroups _root_.Topology

private def frameIsometry (P : SL(2,ℝ)) : ℍ ≃ᵢ ℍ :=
  ⟨(Homeomorph.smul P).toEquiv, isometry_smul ℍ P⟩

/-- On a convex open lifted patch, an actual local isometric marking has
one genuine upstairs isometry. The covering is the original target orbit projection. -/
theorem local_hyperbolic_lift_on_convex_patch (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (e : U ≃ₜ V) (he : LocalHyperbolicInverse Γ Δ e) (P : SL(2,ℝ))
    (D : Set ℂ) (hD : IsOpen D) (hconv : Convex ℝ D) (hDne : D.Nonempty)
    (hpos : ∀ z ∈ D, 0 < z.im)
    (hU : ∀ z : D, OrbitSurface.projection Γ (P • (⟨z.val,hpos z z.property⟩ : ℍ)) ∈ U) :
    ∃ Q : ℍ ≃ᵢ ℍ, ∀ z : D,
      (e ⟨OrbitSurface.projection Γ (P • (⟨z.val,hpos z z.property⟩ : ℍ)),hU z⟩).val =
        OrbitSurface.projection Δ (Q ⟨z.val,hpos z z.property⟩) := by
  classical
  let liftD (z : D) : ℍ := ⟨z.val,hpos z z.property⟩
  have hliftD : Continuous liftD := by
    apply UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    exact continuous_subtype_val
  let src (z : D) : U := ⟨OrbitSurface.projection Γ (P • liftD z),hU z⟩
  have hsrc : Continuous src :=
    ((OrbitSurface.isOpenQuotientMap_projection Γ).continuous.comp ((continuous_const_smul P).comp hliftD)).subtype_mk _
  let f : C(D, OrbitSurface Δ) := ⟨fun z => (e (src z)).val,
    continuous_subtype_val.comp (e.continuous.comp hsrc)⟩
  let z₀ : D := ⟨hDne.choose,hDne.choose_spec⟩
  obtain ⟨w₀, hw₀⟩ := OrbitSurface.projection_surjective Δ (f z₀)
  let : ContractibleSpace D := hconv.contractibleSpace hDne
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let cov := OrbitSurface.projection_isCoveringMap Δ
  obtain ⟨F,⟨_,hF⟩,_⟩ := cov.existsUnique_continuousMap_lifts f z₀ w₀ hw₀
  have hproj (z : D) : OrbitSurface.projection Δ (F z) = f z := congrFun hF z
  have hlocal (z : D) : ∃ Q : ℍ ≃ᵢ ℍ, F =ᶠ[𝓝 z] fun x => Q (liftD x) := by
    have hmem : OrbitSurface.projection Δ (F z) ∈ V := hproj z ▸ (e (src z)).property
    obtain ⟨M,hM⟩ := he (F z) hmem
    obtain ⟨hm₀,hm⟩ := hM.self_of_nhds
    have he₀ : OrbitSurface.projection Γ (M (F z)) = OrbitSurface.projection Γ (P • liftD z) := by
      have h : (⟨OrbitSurface.projection Γ (M (F z)),hm₀⟩ : U) = src z :=
        e.injective (Subtype.ext (hm.trans (hproj z)))
      exact congrArg Subtype.val h
    obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he₀
    let Q : ℍ ≃ᵢ ℍ := ((frameIsometry P).trans (frameIsometry (γ : SL(2,ℝ))⁻¹)).trans M.symm
    have hQ (x : D) : M (Q (liftD x)) = γ⁻¹ • (P • liftD x) := by
      change M (M.symm (((γ : SL(2,ℝ))⁻¹) • (P • liftD x))) = _
      rw [M.apply_symm_apply]
      rfl
    have hQ₀ : Q (liftD z) = F z := by
      apply M.injective
      rw [hQ, ←hγ, inv_smul_smul]
    have hcQ : Continuous (fun x : D => Q (liftD x)) := Q.continuous.comp hliftD
    have hm_event : ∀ᶠ x in 𝓝 z, ∃ hx : OrbitSurface.projection Γ (M (Q (liftD x))) ∈ U,
        (e ⟨_,hx⟩).val = OrbitSurface.projection Δ (Q (liftD x)) := by
      have h := hcQ.continuousAt (x := z)
      change Tendsto (fun x : D => Q (liftD x)) (𝓝 z) (𝓝 (Q (liftD z))) at h
      rw [hQ₀] at h
      exact h.eventually hM
    let τ := cov.isLocalHomeomorph.localInverseAt (F z)
    have hτ : F z ∈ τ.target := by
      exact cov.isLocalHomeomorph.self_mem_localInverseAt_target
    have hFi : ∀ᶠ x in 𝓝 z, F x ∈ τ.target :=
      F.continuous.continuousAt (τ.open_target.mem_nhds hτ)
    have hQi : ∀ᶠ x in 𝓝 z, Q (liftD x) ∈ τ.target :=
      hcQ.continuousAt (τ.open_target.mem_nhds (by rwa [hQ₀]))
    refine ⟨Q,?_⟩
    filter_upwards [hm_event,hFi,hQi] with x hx hFx hQx
    have hπΓ : OrbitSurface.projection Γ (M (Q (liftD x))) = OrbitSurface.projection Γ (P • liftD x) := by
      rw [hQ,OrbitSurface.projection_smul]
    obtain ⟨hx,hex⟩ := hx
    have hes : (⟨OrbitSurface.projection Γ (M (Q (liftD x))),hx⟩ : U) = src x := Subtype.ext hπΓ
    have hπΔ : OrbitSurface.projection Δ (F x) = OrbitSurface.projection Δ (Q (liftD x)) := by
      rw [hproj x, ←hex, hes]
      rfl
    apply τ.symm.injOn hFx hQx
    simpa only [τ,IsLocalHomeomorph.localInverseAt_symm] using hπΔ
  let Fc (z : ℂ) : ℂ := if hz : z ∈ D then (F ⟨z,hz⟩ : ℂ) else 0
  have hgerm (z : D) (Q : ℍ ≃ᵢ ℍ) (hQ : F =ᶠ[𝓝 z] fun x => Q (liftD x)) :
      Fc =ᶠ[𝓝 z.val] actualIsometryExpression Q := by
    rw [← hD.isOpenEmbedding_subtypeVal.map_nhds_eq z]
    change ∀ᶠ x : D in 𝓝 z, Fc x.val = actualIsometryExpression Q x.val
    filter_upwards [hQ] with x hx
    simp only [Fc, x.property, dite_true]
    rw [actualIsometryExpression_coe Q (liftD x)]
    exact congrArg UpperHalfPlane.coe hx
  have hFc : AnalyticOnNhd ℝ Fc D := by
    intro z hz
    let zz : D := ⟨z,hz⟩
    obtain ⟨Q,hQ⟩ := hlocal zz
    exact (actualIsometryExpression_realAnalytic Q (liftD zz)).congr (hgerm zz Q hQ).symm
  obtain ⟨Q,hQ⟩ := hlocal z₀
  have hQc : AnalyticOnNhd ℝ (actualIsometryExpression Q) D :=
    fun z hz => actualIsometryExpression_realAnalytic Q (liftD ⟨z,hz⟩)
  have heq := hFc.eqOn_of_preconnected_of_eventuallyEq hQc hconv.isPreconnected z₀.property (hgerm z₀ Q hQ)
  refine ⟨Q,fun z => ?_⟩
  have hzEq := heq z.property
  rw [show (z : ℂ) = (liftD z : ℂ) from rfl, actualIsometryExpression_coe] at hzEq
  have hFz : F z = Q (liftD z) := by
    apply UpperHalfPlane.coe_injective
    simpa only [Fc, show ((liftD z : ℍ) : ℂ) ∈ D from z.property, dite_true] using hzEq
  exact (hproj z).symm.trans (congrArg (OrbitSurface.projection Δ) hFz)

end WP.V5.Stage1.IsometricTransplant
