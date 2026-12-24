import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningGapScale
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAlgebra
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLayerCake
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNeumannLimit
import Papers.WP.Proof.Spectral.NormalWeakH1LinearOperations.Distribution

/-! The deterministic variational step of (Q.5) on the original finite cut.
The compact weak estimate and the geometric estimate are explicit inputs.
The conclusion uses the full Neumann form on the very same intrinsic piece. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.V5.EndpointWaists WP.V5.DenseGeometry
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Spectral.RelativeGeodesic

private theorem ofReal_sq_div_144_le_of_relative_bound
    {a u : ℝ} {H h : ℝ≥0∞} (ha : 0 < a) (ha₂ : a ≤ 2)
    (hu : u ∈ Ioc 0 1) (hH : ENNReal.ofReal u ≤ H)
    (hcmp : relativeBound (ENNReal.ofReal a) H ≤ h) :
    ENNReal.ofReal (u ^ 2 / 144) ≤ h ^ (2 : ℕ) / 4 := by
  have hu₀ : 0 < u := hu.1
  have hmono :
      relativeBound (ENNReal.ofReal a) (ENNReal.ofReal u) ≤ relativeBound (ENNReal.ofReal a) H := by
    unfold relativeBound
    exact ENNReal.inv_le_inv.mpr (add_le_add (ENNReal.div_le_div_left hH _) le_rfl)
  have hden : 0 < a + (a + 2) * u := by positivity
  have hden₆ : a + (a + 2) * u ≤ 6 := by
    have hu₄ := mul_le_mul (show a + 2 ≤ 4 by linarith) hu.2 hu.1.le (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hratio : ENNReal.ofReal (u / (a + (a + 2) * u)) ≤ h := by
    rw [← relativeBound_ofReal ha hu.1.le]
    exact hmono.trans hcmp
  have h₆ := (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hu.1.le hden hden₆)).trans hratio
  calc
    ENNReal.ofReal (u ^ 2 / 144) = ENNReal.ofReal (u / 6) ^ (2 : ℕ) / 4 := by
      rw [← ENNReal.ofReal_pow (div_nonneg hu₀.le (by norm_num : (0 : ℝ) ≤ 6)),
        ← ENNReal.ofReal_ofNat (n := 4),
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      congr 1
      ring
    _ ≤ h ^ (2 : ℕ) / 4 := ENNReal.div_le_div_right (pow_le_pow_left' h₆ 2) _

/-- Convert the real median coarea estimate to variance about the Bochner
average, as used in the actual Neumann form. The perimeter lower bound is
only needed at almost every level of each of the two squared truncations. -/
theorem average_variance_bound_of_ae_relative_coarea {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (perimeter : Set X → ℝ≥0∞)
    {f : X → ℝ} (hf : Measurable f) (hL2 : MemLp f 2 μ)
    {d : X → ℝ≥0∞} (hd : AEMeasurable d μ) (c : ℝ)
    (hc_plus : μ {x | c < f x} ≤ μ univ / 2)
    (hc_minus : μ {x | f x < c} ≤ μ univ / 2)
    {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hcut_plus : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      h * μ {x | t < (max (f x - c) 0) ^ 2} ≤ perimeter {x | t < (max (f x - c) 0) ^ 2})
    (hcut_minus : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      h * μ {x | t < (max (c - f x) 0) ^ 2} ≤ perimeter {x | t < (max (c - f x) 0) ^ 2})
    (hplus : (∫⁻ t in Ioi (0 : ℝ), perimeter {x | t < (max (f x - c) 0) ^ 2}) ≤
      2 * (∫⁻ x, ENNReal.ofReal (max (f x - c) 0) * d x ∂μ))
    (hminus : (∫⁻ t in Ioi (0 : ℝ), perimeter {x | t < (max (c - f x) 0) ^ 2}) ≤
      2 * (∫⁻ x, ENNReal.ofReal (max (c - f x) 0) * d x ∂μ)) :
    h ^ (2 : ℕ) / 4 *
      (∫⁻ x, ENNReal.ofReal (‖(f x : ℂ) - (⨍ y, (f y : ℂ) ∂μ)‖ ^ 2) ∂μ) ≤
      ∫⁻ x, d x ^ (2 : ℕ) ∂μ := by
  have hcast : MemLp (fun x => (f x : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' hL2
  have hsub : MemLp (fun x => (f x : ℂ) - (c : ℂ)) 2 μ :=
    hcast.sub (memLp_const (c : ℂ))
  have heq : (∫⁻ x, ENNReal.ofReal (‖(f x : ℂ) - (c : ℂ)‖ ^ 2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ := by
    apply lintegral_congr
    intro x
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmass : (∫⁻ x, ENNReal.ofReal ((f x - c) ^ 2) ∂μ) ≠ ⊤ := by
    rw [← heq, l2_square_mass_eq μ hsub]
    exact ENNReal.ofReal_ne_top
  have hmean := (complex_average_minimizes_square_mass μ _ hcast (c : ℂ)).trans_eq heq
  let boundedPerimeter A := max (h * μ A) (perimeter A)
  have hplus' : (∫⁻ t in Ioi (0 : ℝ), boundedPerimeter {x | t < (max (f x - c) 0) ^ 2}) ≤
      2 * (∫⁻ x, ENNReal.ofReal (max (f x - c) 0) * d x ∂μ) := by
    refine (lintegral_congr_ae (hcut_plus.mono fun t ht => ?_)).trans_le hplus
    exact max_eq_right ht
  have hminus' : (∫⁻ t in Ioi (0 : ℝ), boundedPerimeter {x | t < (max (c - f x) 0) ^ 2}) ≤
      2 * (∫⁻ x, ENNReal.ofReal (max (c - f x) 0) * d x ∂μ) := by
    refine (lintegral_congr_ae (hcut_minus.mono fun t ht => ?_)).trans_le hminus
    exact max_eq_right ht
  exact (mul_le_mul_of_nonneg_left hmean bot_le).trans
    (median_cheeger_of_relative_coarea μ boundedPerimeter hf hd c hc_plus hc_minus hh
      (fun _ _ _ => le_max_left _ _) hmass hplus' hminus')

section ComplexVariance

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hI : (interior C).Nonempty)

local notation "μ" => canonicalArea Γ C
local notation "ν" => volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)
local notation "variance" => (fun f : Space Γ C → ℂ =>
  quotientCenteredSquareMass Γ C f (⨍ y, f y ∂μ))
private abbrev realPartComplex (z : ℂ) : ℂ := z.re
private abbrev imaginaryPartComplex (z : ℂ) : ℂ := z.im

/-- The compact real weak-form variance estimate on the actual cut domain.
The coefficient has the form-energy normalization, so a Cheeger lower
bound h is used here at h²/4. -/
def CompactRealWeakVarianceBound (k : ℝ≥0∞) : Prop :=
  ∀ (f : Space Γ C → ℝ), HasCompactSupport f → MemLp f 2 μ →
    ∀ gx gy : Plane → ℝ,
      WeakGradientOn (planeInterior C)
        (domainPlaneLift Γ C hI (fun p => (f p : ℂ)))
        (fun p => (gx p : ℂ)) (fun p => (gy p : ℂ)) →
      domainGradientEnergy Γ C (fun p => (gx p : ℂ)) (fun p => (gy p : ℂ)) ≠ ⊤ →
      k * variance (fun p => (f p : ℂ)) ≤
        domainGradientEnergy Γ C (fun p => (gx p : ℂ)) (fun p => (gy p : ℂ))

private theorem domainGradientEnergy_eq_re_add_im (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {f : Space Γ C → ℂ} {gx gy : Plane → ℂ}
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (hfin : domainGradientEnergy Γ C gx gy ≠ ⊤) :
    domainGradientEnergy Γ C gx gy =
      domainGradientEnergy Γ C (realPartComplex ∘ gx) (realPartComplex ∘ gy) +
      domainGradientEnergy Γ C (imaginaryPartComplex ∘ gx) (imaginaryPartComplex ∘ gy) := by
  obtain ⟨hx, hy⟩ := domain_weak_gradient_coordinates_memLp Γ C hI hc hgeo hw hfin
  let ax (p : ℍ) := (p.im : ℂ) * gx (p.re, p.im)
  let ay (p : ℍ) := (p.im : ℂ) * gy (p.re, p.im)
  have hxR : AEMeasurable (fun p : ℍ => (ax p).re) ν :=
    Complex.continuous_re.measurable.comp_aemeasurable hx.aemeasurable
  have hyR : AEMeasurable (fun p : ℍ => (ay p).re) ν :=
    Complex.continuous_re.measurable.comp_aemeasurable hy.aemeasurable
  have hRe : AEMeasurable (fun p : ℍ => ENNReal.ofReal (p.im ^ 2 *
      (‖((gx (p.re, p.im)).re : ℂ)‖ ^ 2 + ‖((gy (p.re, p.im)).re : ℂ)‖ ^ 2))) ν := by
    convert ((hxR.pow_const 2).add (hyR.pow_const 2)).ennreal_ofReal using 1
    funext p
    congr 1
    simp only [ax, ay, Pi.add_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  simp only [domainGradientEnergy, Function.comp_apply, realPartComplex, imaginaryPartComplex]
  rw [← lintegral_add_left' hRe]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
  ring

variable [IsFiniteMeasure (canonicalArea Γ C)]

/-- Apply the real scalar estimate to the two genuine weak coordinate
projections. Their energies add, and the Bochner average minimizes the
complex variance on the original piece. -/
theorem compact_weak_variance_bound_of_real_parts (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (k : ℝ≥0∞)
    (hreal : CompactRealWeakVarianceBound Γ C hI k)
    (f : Space Γ C → ℂ) (hcomp : HasCompactSupport f) (hL2 : MemLp f 2 μ)
    (gx gy : Plane → ℂ)
    (hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy)
    (hfin : domainGradientEnergy Γ C gx gy ≠ ⊤) :
    k * variance f ≤ domainGradientEnergy Γ C gx gy := by
  let fR := realPartComplex ∘ f
  let fJ := imaginaryPartComplex ∘ f
  let gxR := realPartComplex ∘ gx
  let gyR := realPartComplex ∘ gy
  let gxJ := imaginaryPartComplex ∘ gx
  let gyJ := imaginaryPartComplex ∘ gy
  have hgR : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI fR) gxR gyR := by
    have hLift : domainPlaneLift Γ C hI fR = realPartComplex ∘ domainPlaneLift Γ C hI f := by
      funext p
      by_cases hp : 0 < p.2 <;> simp [hp, domainPlaneLift, fR, realPartComplex]
    rw [hLift]
    exact WP.V5.Spectral.WeakLinear.weak_real_part (planeInterior_isOpen C) hg
  have hgJ : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI fJ) gxJ gyJ := by
    have hLift : domainPlaneLift Γ C hI fJ = imaginaryPartComplex ∘ domainPlaneLift Γ C hI f := by
      funext p
      by_cases hp : 0 < p.2 <;> simp [hp, domainPlaneLift, fJ, imaginaryPartComplex]
    rw [hLift]
    exact WP.V5.Spectral.WeakLinear.weak_imag_part (planeInterior_isOpen C) hg
  have hE : domainGradientEnergy Γ C gx gy =
      domainGradientEnergy Γ C gxR gyR + domainGradientEnergy Γ C gxJ gyJ :=
    domainGradientEnergy_eq_re_add_im Γ C hI hc hgeo hg hfin
  have hfinR : domainGradientEnergy Γ C gxR gyR ≠ ⊤ := by
    intro h
    exact hfin (by simp [hE, h])
  have hfinJ : domainGradientEnergy Γ C gxJ gyJ ≠ ⊤ := by
    intro h
    exact hfin (by simp [hE, h])
  have hR : k * variance fR ≤ domainGradientEnergy Γ C gxR gyR :=
    hreal (Complex.reCLM ∘ f) (hcomp.comp_left Complex.zero_re) (Complex.reCLM.comp_memLp' hL2)
      (Complex.reCLM ∘ gx) (Complex.reCLM ∘ gy) hgR hfinR
  have hJ : k * variance fJ ≤ domainGradientEnergy Γ C gxJ gyJ :=
    hreal (Complex.imCLM ∘ f) (hcomp.comp_left Complex.zero_im) (Complex.imCLM.comp_memLp' hL2)
      (Complex.imCLM ∘ gx) (Complex.imCLM ∘ gy) hgJ hfinJ
  have hL2R : MemLp fR 2 μ :=
    (Complex.ofRealCLM.comp Complex.reCLM).comp_memLp' hL2
  let mR := ⨍ x, fR x ∂μ
  let mJ := ⨍ x, fJ x ∂μ
  have hV : variance f ≤ variance fR + variance fJ := by
    let m : ℂ := ⟨mR.re, mJ.re⟩
    unfold quotientCenteredSquareMass
    refine (complex_average_minimizes_square_mass μ f hL2 m).trans ?_
    have hmeas : AEMeasurable (fun x => ENNReal.ofReal (‖fR x - mR‖ ^ 2)) μ :=
      ((hL2R.aemeasurable.sub aemeasurable_const).norm.pow_const 2).ennreal_ofReal
    rw [← lintegral_add_left' hmeas]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (‖f x - m‖ ^ 2) ≤
      ENNReal.ofReal (‖fR x - mR‖ ^ 2) + ENNReal.ofReal (‖fJ x - mJ‖ ^ 2)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [fR, fJ, Function.comp_apply, m, realPartComplex, imaginaryPartComplex,
      Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [sq_nonneg mR.im, sq_nonneg mJ.im]
  calc
    k * variance f ≤ k * (variance fR + variance fJ) := mul_le_mul_of_nonneg_left hV bot_le
    _ ≤ domainGradientEnergy Γ C gxR gyR + domainGradientEnergy Γ C gxJ gyJ := by
      rw [mul_add]
      exact add_le_add hR hJ
    _ = domainGradientEnergy Γ C gx gy := hE.symm

end ComplexVariance

section FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d →
    Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "D" => pieceDomain Δ F z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "μ" => canonicalArea Γ D
local notation "variance" => (fun f : Space Γ D → ℂ =>
  quotientCenteredSquareMass Γ D f (⨍ y, f y ∂μ))

include hf hs hd in
/-- On a fixed original cut piece the relative isoperimetric comparison and
the compact real weak Cheeger bound yield exactly the (Q.5) scale for the full
Neumann form. No change of area measure, representative, or boundary
condition occurs in the cutoff limit. -/
theorem finiteCut_q5_neumann_gap_of_relative_estimates
    (g n : ℕ) (C₁ c : ℝ)
    (hu : qWaistRatio g n C₁ c ∈ Ioc 0 1)
    (hδ : qPruningLength n ∈ Ioc 0 (2 * Real.arsinh 1))
    (H hN : ℝ≥0∞) (hH : ENNReal.ofReal (qWaistRatio g n C₁ c) ≤ H)
    (hcmp : relativeBound
      (ENNReal.ofReal (1 + qPruningLength n /
        (2 * Real.arsinh (1 / Real.sinh (qPruningLength n / 2))))) H ≤ hN)
    (hcompact : CompactRealWeakVarianceBound Γ D hI (hN ^ (2 : ℕ) / 4)) :
    originalNeumannVarianceGap Γ D hI
      ((c ^ 2 / (144 * C₁ ^ 2)) * (denseEpsilon g n ^ 2 / Real.log ((n : ℝ) + 2) ^ 4)) := by
  rw [← (qWaistRatio_gap_normalization g n C₁ c).2]
  obtain ⟨ha, ha₂⟩ := collar_factor_small hδ.1 hδ.2
  have hcoef := ofReal_sq_div_144_le_of_relative_bound ha ha₂ hu hH hcmp
  apply original_finiteCut_neumann_variance_gap_of_compact_weak Δ hf F hs hd z hz
  intro f hsupport hL2 gx gy hgrad hfinite
  let S := finiteCutQuotientSurface Δ hf F hs hd z hz
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr S.finite_area⟩
  exact (mul_le_mul_of_nonneg_right hcoef bot_le).trans
    (compact_weak_variance_bound_of_real_parts Γ D hI
      (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
      (hN ^ (2 : ℕ) / 4) hcompact f hsupport hL2 gx gy hgrad hfinite)

end FiniteCut

end WP.V5.EndpointCuts
