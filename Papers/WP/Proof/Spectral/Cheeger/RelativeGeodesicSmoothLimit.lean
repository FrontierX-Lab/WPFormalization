import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaH1
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaL2Limit
import Papers.WP.Proof.Geometry.ActualDomainWeakEnergy.DomainWeakEnergy

/-! Continuity of the original weak energy under strong approximation on
the same finite cut. The difference of the actual weak gradients is the
gradient of the approximation error. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped _root_.Topology UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem weakGradientOn_sub {W : Set Plane} (hW : IsOpen W)
    {u ux uy v vx vy : Plane → ℂ}
    (hu : WeakGradientOn W u ux uy) (hv : WeakGradientOn W v vx vy) :
    WeakGradientOn W (u - v) (ux - vx) (uy - vy) := by
  refine ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hu.2.2.1.sub hv.2.2.1, ?_⟩
  intro φ hφ hc hsupport
  have hU := weakGradientOn_full_formula hu φ hφ hc hsupport
  have hV := weakGradientOn_full_formula hv φ hφ hc hsupport
  have hsub (dir : Plane) {du dv : Plane → ℂ}
      (hdu : LocallyIntegrableOn du W volume) (hdv : LocallyIntegrableOn dv W volume)
      (hu' : (∫ p, u p * (fderiv ℝ φ p dir : ℂ)) = -(∫ p, du p * (φ p : ℂ)))
      (hv' : (∫ p, v p * (fderiv ℝ φ p dir : ℂ)) = -(∫ p, dv p * (φ p : ℂ))) :
      (∫ p in W, (u - v) p * (fderiv ℝ φ p dir : ℂ)) =
        -(∫ p in W, (du - dv) p * (φ p : ℂ)) := by
    let ψ := fun p => fderiv ℝ φ p dir
    have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hcψ : HasCompactSupport ψ := hc.fderiv_apply ℝ dir
    have hsψ : tsupport ψ ⊆ W := (tsupport_fderiv_apply_subset ℝ dir).trans hsupport
    change (∫ p in W, (u - v) p * (ψ p : ℂ)) = -(∫ p in W, (du - dv) p * (φ p : ℂ))
    rw [actual_test_mul_integral_full W ψ hsψ, actual_test_mul_integral_full W φ hsupport]
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (actual_test_mul_integrable hW ψ hψ hcψ hsψ u hu.1)
          (actual_test_mul_integrable hW ψ hψ hcψ hsψ v hv.1),
        integral_sub (actual_test_mul_integrable hW φ hφ hc hsupport du hdu)
          (actual_test_mul_integrable hW φ hφ hc hsupport dv hdv)]
    change (∫ p, u p * (fderiv ℝ φ p dir : ℂ)) - (∫ p, v p * (fderiv ℝ φ p dir : ℂ)) = _
    rw [hu', hv']
    ring
  exact ⟨hsub (1, 0) hu.2.1 hv.2.1 hU.1 hV.1, hsub (0, 1) hu.2.2.1 hv.2.2.1 hU.2 hV.2⟩

/-- Distributional derivatives subtract on an arbitrary open plane set. -/
theorem actual_weakGradientOn_sub {W : Set Plane} (hW : IsOpen W)
    {u ux uy v vx vy : Plane → ℂ}
    (hu : WeakGradientOn W u ux uy) (hv : WeakGradientOn W v vx vy) :
    WeakGradientOn W (u - v) (ux - vx) (uy - vy) :=
  weakGradientOn_sub hW hu hv

private def weightedCoordinate (g : Plane → ℂ) (p : ℍ) : ℂ :=
  (p.im : ℂ) * g (p.re, p.im)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hI : (interior C).Nonempty)

local notation "μ" => volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)

private theorem weighted_masses (gx gy : Plane → ℂ)
    (hx : MemLp (weightedCoordinate gx) 2 μ) :
    domainGradientEnergy Γ C gx gy =
      (∫⁻ p, ENNReal.ofReal (‖weightedCoordinate gx p‖ ^ 2) ∂μ) +
        (∫⁻ p, ENNReal.ofReal (‖weightedCoordinate gy p‖ ^ 2) ∂μ) := by
  unfold domainGradientEnergy
  rw [← lintegral_add_left' (hx.aemeasurable.norm.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  simp only [weightedCoordinate, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos p.im_pos, mul_pow, mul_add]

/-- The actual weak energy is continuous for sequences of finite-energy
functions whose original weak energy of the difference tends to zero. -/
theorem domainWeakEnergy_tendsto_of_strong_errors
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    {u : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hu : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (huFin : domainGradientEnergy Γ C gx gy ≠ ⊤)
    (fs : ℕ → Space Γ C → ℂ)
    (hfs : ∀ n, ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fs n)) (planeInterior C))
    (hfin : ∀ n, domainWeakEnergy Γ C hI (fs n) < ⊤)
    (herr : Tendsto (fun n => domainWeakEnergy Γ C hI (u - fs n)) atTop (𝓝 0)) :
    Tendsto (fun n => domainWeakEnergy Γ C hI (fs n)) atTop
      (𝓝 (domainGradientEnergy Γ C gx gy)) := by
  let lift := domainPlaneLift Γ C hI
  let GX := fun n p => fderiv ℝ (lift (fs n)) p (1, 0)
  let GY := fun n p => fderiv ℝ (lift (fs n)) p (0, 1)
  have hO : IsOpen (planeInterior C) := planeInterior_isOpen C
  have hG n : WeakGradientOn (planeInterior C) (lift (fs n)) (GX n) (GY n) :=
    weakGradientOn_of_C1 hO _ (hfs n)
  have hE n := domainWeakEnergy_eq_gradientEnergy Γ C hI hc hgeo (hG n)
  have hGfin n : domainGradientEnergy Γ C (GX n) (GY n) ≠ ⊤ :=
    ne_of_lt ((hE n) ▸ hfin n)
  have hEerr n : domainWeakEnergy Γ C hI (u - fs n) =
      domainGradientEnergy Γ C (gx - GX n) (gy - GY n) := by
    apply domainWeakEnergy_eq_gradientEnergy Γ C hI hc hgeo
    apply weakGradientOn_congr hO.measurableSet (weakGradientOn_sub hO hu (hG n))
    rintro p ⟨hpos, _⟩
    simp only [lift, domainPlaneLift, dite_eq_left hpos, Pi.sub_apply]
  obtain ⟨hx, hy⟩ := domain_weak_gradient_coordinates_memLp Γ C hI hc hgeo hu huFin
  have hGmem n := domain_weak_gradient_coordinates_memLp Γ C hI hc hgeo (hG n) (hGfin n)
  have hlin (g d : Plane → ℂ) :
      weightedCoordinate (g - d) = weightedCoordinate g - weightedCoordinate d := by
    funext p
    simp only [weightedCoordinate, Pi.sub_apply, mul_sub]
  have hErrEq n : domainWeakEnergy Γ C hI (u - fs n) =
      (∫⁻ p, ENNReal.ofReal (‖weightedCoordinate (GX n) p - weightedCoordinate gx p‖ ^ 2) ∂μ) +
      (∫⁻ p, ENNReal.ofReal (‖weightedCoordinate (GY n) p - weightedCoordinate gy p‖ ^ 2) ∂μ) := by
    rw [hEerr n, weighted_masses Γ C (gx - GX n) (gy - GY n)
      (by rw [hlin]; exact hx.sub (hGmem n).1)]
    simp only [hlin, Pi.sub_apply]
    congr 1 <;> apply lintegral_congr <;> intro p <;> rw [norm_sub_rev]
  simp only [hErrEq] at herr
  have hLimX : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      (‖weightedCoordinate (GX n) p - weightedCoordinate gx p‖ ^ 2) ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze herr (fun _ => bot_le) (fun _ => le_self_add)
  have hLimY : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      (‖weightedCoordinate (GY n) p - weightedCoordinate gy p‖ ^ 2) ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze herr (fun _ => bot_le) (fun _ => le_add_self)
  have hMassN n := (hE n).trans (weighted_masses Γ C _ _ (hGmem n).1)
  simp only [hMassN, weighted_masses Γ C _ _ hx]
  exact (l2_square_mass_tendsto μ hx (fun n => (hGmem n).1) hLimX).add
    (l2_square_mass_tendsto μ hy (fun n => (hGmem n).2) hLimY)

local notation "area" => canonicalArea Γ C

/-- An original variance bound passes from strongly approximating smooth
tests to the actual weak H¹ function at exactly the same coefficient. -/
theorem finiteCut_weak_variance_bound_of_smooth_limits [IsFiniteMeasure area]
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    {u : Space Γ C → ℂ} (huL2 : MemLp u 2 area) {gx gy : Plane → ℂ}
    (hu : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (huFin : domainGradientEnergy Γ C gx gy ≠ ⊤)
    (fs : ℕ → Space Γ C → ℂ) (hfsL2 : ∀ n, MemLp (fs n) 2 area)
    (hfs : ∀ n, ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (fs n)) (planeInterior C))
    (hfin : ∀ n, domainWeakEnergy Γ C hI (fs n) < ⊤)
    (hL2 : Tendsto (fun n => eLpNorm (u - fs n) 2 area) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n => domainWeakEnergy Γ C hI (u - fs n)) atTop (𝓝 0))
    {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hbound : ∀ n,
      k * (∫⁻ p, ENNReal.ofReal (‖fs n p - (⨍ y, fs n y ∂area)‖ ^ 2) ∂area) ≤
        domainWeakEnergy Γ C hI (fs n)) :
    k * (∫⁻ p, ENNReal.ofReal (‖u p - (⨍ y, u y ∂area)‖ ^ 2) ∂area) ≤
      domainGradientEnergy Γ C gx gy := by
  have hEq n : (∫⁻ p, ENNReal.ofReal (‖fs n p - u p‖ ^ 2) ∂area) =
      eLpNorm (u - fs n) 2 area ^ (2 : ℕ) := by
    calc
      _ = ∫⁻ p, ENNReal.ofReal (‖(u - fs n) p‖ ^ 2) ∂area := by
        apply lintegral_congr
        intro p
        simp only [Pi.sub_apply, norm_sub_rev]
      _ = _ := by
        have hdiff := huL2.sub (hfsL2 n)
        rw [l2_square_mass_eq area hdiff, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          Lp.enorm_toLp]
  have hErr : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal (‖fs n p - u p‖ ^ 2) ∂area)
      atTop (𝓝 0) := by
    simp only [hEq]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using (ENNReal.Tendsto.pow (n := 2) hL2)
  have hV := l2_centered_square_mass_tendsto area huL2 hfsL2 hErr
  have hE := domainWeakEnergy_tendsto_of_strong_errors Γ C hI hc hgeo hu huFin fs hfs hfin hEnergy
  exact le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul hV (Or.inr hk)) hE hbound

end WP.Spectral.RelativeGeodesic
