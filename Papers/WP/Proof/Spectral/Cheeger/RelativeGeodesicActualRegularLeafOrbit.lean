import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafIntegralSmoothness
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutData
import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates

/-! Genuine smooth regular orbit curves from nonzero manifold velocities. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

set_option backward.isDefEq.respectTransparency false in
/-- A genuine smooth nonstationary orbit has a regular local lift
through any prescribed actual point over the given time. -/
theorem actual_regular_orbit_local_lift_from_manifold_velocity
    (p : ℝ → OrbitSurface Γ) (t : ℝ) (a : ℍ) (ha : π a = p t)
    (hp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ p t)
    (hD : (mfderiv 𝓘(ℝ) 𝓘(ℝ,ℂ) p t) (1 : ℝ) ≠ 0) :
    ∃ q : ℝ → ℍ, q t = a ∧ p =ᶠ[𝓝 t] π ∘ q ∧
      ContDiffAt ℝ ∞ (fun s => (q s : ℂ)) t ∧ deriv (fun s => (q s : ℂ)) t ≠ 0 := by
  let L := OrbitSurface.localInverse Γ a
  let q := L ∘ p
  have hA : a ∈ L.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hP : p t ∈ L.source := by
    rw [← ha]
    simpa only [L,OrbitSurface.localInverse_symm] using L.map_target hA
  have hAt : q t = a := by
    change L (p t) = a
    rw [← ha]
    simpa only [L,OrbitSurface.localInverse_symm] using L.right_inv hA
  have hEq : p =ᶠ[𝓝 t] π ∘ q := by
    filter_upwards [hp.continuousAt (L.open_source.mem_nhds hP)] with s hs
    change p s = π (L (p s))
    simpa only [L,OrbitSurface.localInverse_symm] using (L.left_inv hs).symm
  have hLc := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hP)).of_le
    (show (⊤ : ℕ∞) ≤ ω from le_top)
  have hQC : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ q t := hLc.comp t hp
  have hπCo : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ ((↑) : ℍ → ℂ) (q t) :=
    (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe (q t))).of_le le_top
  let r (s : ℝ) := (q s : ℂ)
  have hr : ContDiffAt ℝ ∞ r t := (hπCo.comp t hQC).contDiffAt
  refine ⟨q,hAt,hEq,hr,?_⟩
  intro he
  let P : ℂ → OrbitSurface Γ := π ∘ UpperHalfPlane.ofComplex
  have hUp := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex (q t).im_pos)).of_le
    (show (⊤ : ℕ∞) ≤ ω from le_top)
  have hπ : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ π (UpperHalfPlane.ofComplex (r t)) :=
    (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ (UpperHalfPlane.ofComplex (r t)))).of_le le_top
  have hPs : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P (r t) := hπ.comp (r t) hUp
  have hDr : HasDerivAt r 0 t := by rw [← he]; exact (hr.differentiableAt (by simp)).hasDerivAt
  have hD₀ : HasFDerivAt r (0 : ℝ →L[ℝ] ℂ) t := by
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hDr.hasFDerivAt
  have hDP := hPs.mdifferentiableAt (by simp) |>.hasMFDerivAt.comp t hD₀.hasMFDerivAt
  have hV := hDP.mfderiv
  have hEq' : p =ᶠ[𝓝 t] P ∘ r := hEq.mono (fun s hs => by
    change p s = π (UpperHalfPlane.ofComplex (q s : ℂ))
    rw [UpperHalfPlane.ofComplex_apply]
    exact hs)
  have hM := hEq'.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,ℂ))
  apply hD
  rw [hM,hV,ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero,zero_apply]

/-- Nonzero smooth manifold velocities give the original regular orbit condition. -/
theorem regularOrbitCurveAt_of_manifold_velocity (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ p t)
    (hD : (mfderiv 𝓘(ℝ) 𝓘(ℝ,ℂ) p t) (1 : ℝ) ≠ 0) : regularOrbitCurveAt Γ p t := by
  obtain ⟨a,ha⟩ := OrbitSurface.projection_surjective Γ (p t)
  obtain ⟨q,_,hpq,hS,hR⟩ := actual_regular_orbit_local_lift_from_manifold_velocity p t a ha hp hD
  exact ⟨q,hpq,hS,hR⟩

/-- Nonconstant affine time changes preserve the literal regular orbit condition. -/
theorem regularOrbitCurveAt_affine_time (p : ℝ → OrbitSurface Γ) (t α β : ℝ) (hα : α ≠ 0)
    (h : regularOrbitCurveAt Γ p (α * t + β)) :
    regularOrbitCurveAt Γ (fun s => p (α * s + β)) t := by
  obtain ⟨q,hq,hS,hR⟩ := h
  let B (s : ℝ) := α * s + β
  have hB : ContDiff ℝ ∞ B := by dsimp [B]; fun_prop
  have hB' : HasDerivAt B α t := by
    simpa [B] using ((hasDerivAt_id t).const_mul α).add_const β
  have hSmooth : ContDiffAt ℝ ∞ ((fun s : ℝ => (q s : ℂ)) ∘ B) t :=
    ContDiffAt.comp (g := fun s : ℝ => (q s : ℂ)) (f := B) t hS hB.contDiffAt
  refine ⟨q ∘ B, hB.continuous.continuousAt.tendsto.eventually hq, hSmooth,?_⟩
  change deriv ((fun s => (q s : ℂ)) ∘ B) t ≠ 0
  have hd := (hS.differentiableAt (by simp)).hasDerivAt.scomp t hB'
  rw [hd.deriv]
  exact smul_ne_zero hα hR

/-- Nonconstant affine time changes preserve the original transverse
endpoint condition. -/
theorem orbitCurveTransverseAt_affine_time {C : Set ℍ}
    (p : ℝ → OrbitSurface Γ) (t α β : ℝ) (hα : α ≠ 0)
    (h : orbitCurveTransverseAt Γ C p (α * t + β)) :
    orbitCurveTransverseAt Γ C (fun s => p (α * s + β)) t := by
  obtain ⟨q,ρ,hq,hS,hρ,hρ₀,hSide,hReg⟩ := h
  let B (s : ℝ) := α * s + β
  have hB : ContDiff ℝ ∞ B := by dsimp [B]; fun_prop
  have hB' : HasDerivAt B α t := by
    simpa [B] using ((hasDerivAt_id t).const_mul α).add_const β
  have hSmooth : ContDiffAt ℝ ∞ ((fun s : ℝ => (q s : ℂ)) ∘ B) t :=
    ContDiffAt.comp (g := fun s : ℝ => (q s : ℂ)) (f := B) t hS hB.contDiffAt
  refine ⟨q ∘ B,ρ,hB.continuous.continuousAt.tendsto.eventually hq,hSmooth,hρ,hρ₀,hSide,?_⟩
  have hDQ : HasDerivAt (fun s => ρ (q s : ℂ)) (deriv (fun s => ρ (q s : ℂ)) (B t)) (B t) :=
    ((hρ.comp (B t) hS).differentiableAt (by simp)).hasDerivAt
  have hd := hDQ.scomp t hB'
  change deriv ((fun s => ρ (q s : ℂ)) ∘ B) t ≠ 0
  rw [hd.deriv]
  exact smul_ne_zero hα hReg

end WP.Spectral.RelativeGeodesic
