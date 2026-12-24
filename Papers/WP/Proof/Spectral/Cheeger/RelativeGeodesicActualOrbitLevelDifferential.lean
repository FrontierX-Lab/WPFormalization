import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOrbitLevelTangent

/-! Tangency and regularity for the original ambient Hamiltonian level field. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff UpperHalfPlane MatrixGroups Manifold

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- In every original covering sheet the projection has injective real differential. -/
theorem originalComplexOrbitProjection_mfderiv_injective (z : ℍ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (originalComplexOrbitProjection Γ) (z : ℂ)) := by
  let P := originalComplexOrbitProjection Γ
  let l := OrbitSurface.localInverse Γ z
  let k (q : OrbitSurface Γ) : ℂ := (l q : ℍ)
  have hz : z ∈ l.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hπ : OrbitSurface.projection Γ z ∈ l.source := by
    simpa only [l, OrbitSurface.localInverse_symm] using l.map_target hz
  have hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (z : ℂ) :=
    (originalComplexOrbitProjection_contMDiffAt Γ (z : ℂ) z.im_pos).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (P (z : ℂ)) := by
    rw [show P (z : ℂ) = OrbitSurface.projection Γ z from originalComplexOrbitProjection_apply Γ z]
    have hl := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ z hπ))
    have hcoe := real_contMDiffAt_of_complex
      (UpperHalfPlane.contMDiff_coe (l (OrbitSurface.projection Γ z)))
    exact (hcoe.comp _ hl).mdifferentiableAt (by simp)
  have hn : UpperHalfPlane.ofComplex ⁻¹' l.target ∈ 𝓝 (z : ℂ) := by
    apply (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) z.im_pos).continuousAt.eventually_mem
    rw [UpperHalfPlane.ofComplex_apply]
    exact l.open_target.mem_nhds hz
  have hOpen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have heq : (id : ℂ → ℂ) =ᶠ[𝓝 (z : ℂ)] k ∘ P := by
    filter_upwards [hn, hOpen.mem_nhds z.im_pos] with w hw hwu
    let x : ℍ := ⟨w, hwu⟩
    have hx : x ∈ l.target := by
      change UpperHalfPlane.ofComplex (x : ℂ) ∈ l.target at hw
      rwa [UpperHalfPlane.ofComplex_apply] at hw
    change (x : ℂ) = ((l (P (x : ℂ)) : ℍ) : ℂ)
    rw [show P (x : ℂ) = OrbitSurface.projection Γ x from originalComplexOrbitProjection_apply Γ x]
    have h := l.right_inv hx
    rw [show l.symm = OrbitSurface.projection Γ from OrbitSurface.localInverse_symm Γ z] at h
    exact congrArg UpperHalfPlane.coe h.symm
  have hD := ((hk.hasMFDerivAt.comp (z : ℂ) hP.hasMFDerivAt).congr_of_eventuallyEq_abuse heq).mfderiv
  rw [mfderiv_id] at hD
  intro x y hxy
  have h := congrArg (fun v : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (P (z : ℂ))) v) hxy
  change ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (P (z : ℂ))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (z : ℂ))) x =
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (P (z : ℂ))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (z : ℂ))) y at h
  rw [← hD] at h
  exact h

/-- The actual ambient tangent annihilates the smooth scalar differential. -/
theorem originalOrbitLevelTangent_annihilates (F : OrbitSurface Γ → ℝ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) (q : OrbitSurface Γ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F q (originalOrbitLevelTangent Γ F q) = 0 := by
  let z := OrbitSurface.representative Γ q
  let P := originalComplexOrbitProjection Γ
  let f := F ∘ P
  have hz : P (z : ℂ) = q := (originalComplexOrbitProjection_apply Γ z).trans
    (OrbitSurface.representative_rightInverse Γ q)
  have hP : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (z : ℂ) :=
    (originalComplexOrbitProjection_contMDiffAt Γ (z : ℂ) z.im_pos).mdifferentiableAt (by simp)
  have ha := (hF (P (z : ℂ))).mdifferentiableAt (by simp)
  have hD := mfderiv_comp _ ha hP
  rw [mfderiv_eq_fderiv] at hD
  have he : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F q : ℂ →L[ℝ] ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F (P (z : ℂ)) := mfderiv_congr_point hz.symm
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F q : ℂ →L[ℝ] ℝ)
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P (z : ℂ)) (actualPoincareLevelTangent f z)) = 0
  rw [he]
  refine (DFunLike.congr_fun hD (actualPoincareLevelTangent f z)).symm.trans ?_
  change fderiv ℝ f (z : ℂ) (z.im ^ 2 • orientedLevelTangent (fderiv ℝ f (z : ℂ))) = 0
  rw [map_smul, orientedLevelTangent_tangent, smul_zero]

/-- A noncritical projected original scalar has nonzero level tangent. -/
theorem originalOrbitLevelTangent_ne_zero_at_lift (F : OrbitSurface Γ → ℝ)
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F) (z : ℍ)
    (hReg : fderiv ℝ (F ∘ originalComplexOrbitProjection Γ) (z : ℂ) ≠ 0) :
    originalOrbitLevelTangent Γ F (OrbitSurface.projection Γ z) ≠ 0 := by
  let q := OrbitSurface.projection Γ z
  let a := OrbitSurface.representative Γ q
  have he := originalOrbitLevelTangentAtLift_eq_of_projection_eq Γ F hF
    (OrbitSurface.representative_rightInverse Γ q : OrbitSurface.projection Γ a = q)
  change (originalOrbitLevelTangentAtLift Γ F a : ℂ) ≠ 0
  rw [← he]
  intro hz
  have hw := (originalComplexOrbitProjection_mfderiv_injective Γ z)
    (hz.trans (map_zero _).symm)
  exact (smul_ne_zero (pow_ne_zero 2 z.im_ne_zero) (orientedLevelTangent_ne_zero hReg)) hw

end WP.Spectral.RelativeGeodesic
