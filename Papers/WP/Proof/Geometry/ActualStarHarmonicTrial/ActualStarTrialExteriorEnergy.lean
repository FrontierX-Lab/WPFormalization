import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity

/-! The constructed trial has ZERO actual weak Dirichlet density on the
whole exterior, proved componentwise by uniqueness of weak gradients.
Finitely many true components are supplied by actual finite-area geometry. -/

noncomputable section
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_exterior_gradient_zero (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c) (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy) :
    ∀ᵐ z : ℍ ∂volume, OrbitSurface.projection Gamma z ∈ actualStarTrialExterior Gamma F R →
      Gx (z.re, z.im) = 0 ∧ Gy (z.re, z.im) = 0 := by
  let := finite_components Gamma F hf hs hd
  let Q (v : Components Gamma F) := actualQuotientOpenLift Gamma
    (componentImage Gamma F v ∩ actualStarTrialExterior Gamma F R)
  have hQ (v : Components Gamma F) : IsOpen (Q v) := planeInterior_isOpen _
  have hlocal (v : Components Gamma F) : ∀ᵐ p ∂volume, p ∈ Q v → Gx p = 0 ∧ Gy p = 0 := by
    have h := weakGradientOn_unique (hQ v) (weakGradientOn_mono (fun _ hp => hp.1) hw)
      (actualGlobalStarTrial_exterior_component_weak Gamma F hs hd R hR a v)
    have hx := (ae_restrict_iff' (hQ v).measurableSet).mp h.1
    have hy := (ae_restrict_iff' (hQ v).measurableSet).mp h.2
    filter_upwards [hx, hy] with p hx hy
    exact fun hp => ⟨hx hp, hy hp⟩
  have hall := upperHalfPlane_ae_of_plane_ae (ae_all_iff.mpr hlocal)
  filter_upwards [hall] with z hz
  intro hext
  have hcomp := actualStarTrialExterior_subset_complement Gamma F R hR hext
  let v : Components Gamma F := ConnectedComponents.mk ⟨OrbitSurface.projection Gamma z, hcomp⟩
  have hv : OrbitSurface.projection Gamma z ∈ componentImage Gamma F v :=
    (componentImage_iff Gamma F v ⟨_, hcomp⟩).mpr rfl
  have hmem : (z.re, z.im) ∈ Q v := by
    refine ⟨z.im_pos, ?_⟩
    have hopen := ((componentImage_open Gamma F v).inter
      (actualStarTrialExterior_open Gamma F R)).preimage (OrbitSurface.continuous_projection Gamma)
    rw [hopen.interior_eq]
    exact ⟨hv, hext⟩
  exact hz v hmem

theorem actualGlobalStarTrial_exterior_energy_zero (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c) (a : Components Gamma F → ℂ) (Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane
      (planeLift Gamma (actualGlobalStarTrial Gamma F hs hd R a)) Gx Gy) :
    (∫⁻ z : ℍ in OrbitSurface.fundamentalDomain Gamma ∩
        OrbitSurface.projection Gamma ⁻¹' actualStarTrialExterior Gamma F R,
      ENNReal.ofReal (z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2))) = 0 := by
  let D := OrbitSurface.projection Gamma ⁻¹' actualStarTrialExterior Gamma F R
  let rho := fun z : ℍ => ENNReal.ofReal
    (z.im ^ 2 * (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2))
  have hD : MeasurableSet D := ((actualStarTrialExterior_open Gamma F R).preimage
    (OrbitSurface.continuous_projection Gamma)).measurableSet
  have hAE : D.indicator rho =ᵐ[volume] 0 := by
    filter_upwards [actualGlobalStarTrial_exterior_gradient_zero Gamma F hs hd hf R hR a Gx Gy hw]
      with z hz
    by_cases hmem : z ∈ D
    · rw [indicator_of_mem hmem]
      have h := hz hmem
      simp only [rho, h.1, h.2, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
    · exact indicator_of_notMem hmem rho
  have hzero : (∫⁻ z in OrbitSurface.fundamentalDomain Gamma, D.indicator rho z) = 0 := by
    rw [lintegral_congr_ae (ae_restrict_of_ae hAE)]
    simp only [Pi.zero_apply, lintegral_zero]
  rw [lintegral_indicator hD, Measure.restrict_restrict hD, inter_comm] at hzero
  exact hzero

end WP.V5.Stage1.FermiCollar
