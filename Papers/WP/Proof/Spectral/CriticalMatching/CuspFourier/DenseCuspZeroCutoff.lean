import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspZeroForm
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspCutoffGeometry
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaLocalProduct

/-! The weak-form mass and energy estimates for a cusp cutoff on the original
quotient. The estimates are localized to the set where the cutoff varies. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving
open WP.Spectral.RelativeGeodesic WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "area" => ActualPDE.surfaceArea Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem lifted_plane_apply (f : ActualPDE.Surface Γ → ℂ) (z : ℍ) :
    planeLift Γ f (z.re, z.im) = f (OrbitSurface.projection Γ z) := by
  simp only [planeLift, ActualPDE.zeroExtendedLift, dite_eq_left z.im_pos]
  rfl

private theorem product_energy_pointwise (u gx gy : ℂ) (q dx dy y : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    y ^ 2 * (‖gx * (q : ℂ) + u * (dx : ℂ)‖ ^ 2 + ‖gy * (q : ℂ) + u * (dy : ℂ)‖ ^ 2) ≤
      2 * (y ^ 2 * (‖gx‖ ^ 2 + ‖gy‖ ^ 2)) + 2 * ((y * dx) ^ 2 + (y * dy) ^ 2) * ‖u‖ ^ 2 := by
  have hterm (g : ℂ) (d : ℝ) :
      ‖g * (q : ℂ) + u * (d : ℂ)‖ ^ 2 ≤ 2 * (‖g‖ ^ 2 + ‖u‖ ^ 2 * d ^ 2) := by
    have h₁ : ‖g * (q : ℂ)‖ ≤ ‖g‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq.2 (norm_nonneg g)
    calc
      _ ≤ (‖g‖ + ‖u * (d : ℂ)‖) ^ 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left h₁ _)
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [sq_nonneg (‖g‖ - ‖u‖ * |d|), sq_abs d]
  calc
    _ ≤ y ^ 2 * (2 * (‖gx‖ ^ 2 + ‖u‖ ^ 2 * dx ^ 2) +
        2 * (‖gy‖ ^ 2 + ‖u‖ ^ 2 * dy ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hterm gx dx) (hterm gy dy)) (sq_nonneg _)
    _ = _ := by ring

/-- Cutting off a finite-energy weak function on the actual surface loses
only the mass on the designated tails. The product-rule energy error is
controlled by the same tail mass and the real hyperbolic gradient bound. -/
theorem weak_cutoff_mass_energy (T : Set (ActualPDE.Surface Γ)) (hT : MeasurableSet T)
    (χ : ActualPDE.Surface Γ → ℝ) (hχ : Measurable χ) (hq₀ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχone : EqOn χ (fun _ => 1) Tᶜ) (q : Plane → ℝ)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q upperPlane)
    (hlift : ∀ z : ℍ, q (z.re, z.im) = χ (OrbitSurface.projection Γ z))
    (B : ℝ) (hderiv : ∀ z : ℍ,
      (z.im * testX q (z.re, z.im)) ^ 2 + (z.im * testY q (z.re, z.im)) ^ 2 ≤
        (T.indicator fun _ => B ^ 2) (OrbitSurface.projection Γ z))
    {f : ActualPDE.Surface Γ → ℂ} (hf : MemLp f 2 area)
    {gx gy : Plane → ℂ} (hg : IsWeakGradient Γ f gx gy) :
    let v := fun x => f x * (χ x : ℂ)
    MemLp v 2 area ∧ squareMass f univ ≤ squareMass v univ + squareMass f T ∧
      weakEnergy Γ v ≤ 2 * weakEnergy Γ f + ENNReal.ofReal (2 * B ^ 2) * squareMass f T := by
  dsimp only
  let v := fun x => f x * (χ x : ℂ)
  let Gx := fun p => gx p * (q p : ℂ) + planeLift Γ f p * (testX q p : ℂ)
  let Gy := fun p => gy p * (q p : ℂ) + planeLift Γ f p * (testY q p : ℂ)
  have hv : MemLp v 2 area := by
    apply hf.norm.mono' (hf.aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp hχ).aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    change ‖f x * (χ x : ℂ)‖ ≤ ‖f x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hq₀ x).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq₀ x).2 (norm_nonneg (f x))
  have hvgrad : IsWeakGradient Γ v Gx Gy := by
    have hopen : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    apply weakGradientOn_congr hopen.measurableSet
      (weakGradient_mul_smooth_cutoff_on hopen hg q hq)
    intro p hp
    let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
    change planeLift Γ f (z.re, z.im) * (q (z.re, z.im) : ℂ) = planeLift Γ v (z.re, z.im)
    rw [lifted_plane_apply, lifted_plane_apply, hlift]
  refine ⟨hv, ?_, ?_⟩
  · unfold squareMass
    simp only [Measure.restrict_univ]
    rw [← lintegral_add_compl _ hT]
    nth_rw 1 [add_comm]
    apply add_le_add_left
    have eqoff : (∫⁻ x in Tᶜ, ENNReal.ofReal (‖f x‖ ^ 2) ∂area) =
        ∫⁻ x in Tᶜ, ENNReal.ofReal (‖v x‖ ^ 2) ∂area := by
      apply setLIntegral_congr_fun hT.compl
      intro x hx
      simp [v, hχone hx]
    rw [eqoff]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  · rw [weakEnergy_eq_gradientEnergy Γ hvgrad, weakEnergy_eq_gradientEnergy Γ hg]
    let μ := (volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain Γ)
    let P := OrbitSurface.projection Γ
    let A (z : ℍ) := ENNReal.ofReal (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2))
    let F (x : ActualPDE.Surface Γ) := ENNReal.ofReal (‖f x‖ ^ 2)
    have hP : MeasurePreserving P μ area := by
      refine ⟨OrbitSurface.measurable_projection Γ, ?_⟩
      exact (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm
    have hF : AEMeasurable (T.indicator F) area := hf.aemeasurable.norm.pow_const 2 |>.ennreal_ofReal |>.indicator hT
    have hPF : AEMeasurable (fun z => T.indicator F (P z)) μ := hF.comp_quasiMeasurePreserving hP.quasiMeasurePreserving
    change (∫⁻ z, ENNReal.ofReal (z.im ^ 2 *
      (‖Gx (z.re, z.im)‖ ^ 2 + ‖Gy (z.re, z.im)‖ ^ 2)) ∂μ) ≤
      2 * (∫⁻ z, A z ∂μ) + ENNReal.ofReal (2 * B ^ 2) * squareMass f T
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (2 * B ^ 2) * T.indicator F (P z) + 2 * A z ∂μ := by
        apply lintegral_mono
        intro z
        have hqz := hq₀ (P z)
        rw [← hlift z] at hqz
        have h := product_energy_pointwise (f (P z)) (gx (z.re, z.im)) (gy (z.re, z.im))
          (q (z.re, z.im)) (testX q (z.re, z.im)) (testY q (z.re, z.im)) z.im hqz
        dsimp only [Gx, Gy, A]
        rw [lifted_plane_apply]
        apply (ENNReal.ofReal_le_ofReal h).trans
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat, add_comm]
        apply add_le_add_left
        by_cases hz : P z ∈ T
        · have hd := hderiv z
          rw [indicator_of_mem hz] at hd ⊢
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
        · have hd := hderiv z
          rw [indicator_of_notMem hz] at hd ⊢
          have he : (z.im * testX q (z.re, z.im)) ^ 2 + (z.im * testY q (z.re, z.im)) ^ 2 = 0 :=
            le_antisymm hd (by positivity)
          simp [he]
      _ = _ := by
        have hmap : (∫⁻ z, T.indicator F (P z) ∂μ) = squareMass f T := by
          calc
            _ = ∫⁻ x, T.indicator F x ∂Measure.map P μ :=
              (lintegral_map' (hP.map_eq.symm ▸ hF) hP.measurable.aemeasurable).symm
            _ = _ := by rw [hP.map_eq, lintegral_indicator hT]; rfl
        rw [lintegral_add_left' (hPF.const_mul _), lintegral_const_mul'' _ hPF,
          lintegral_const_mul' 2 A (by simp), hmap, add_comm]

/-- Finiteness of the genuine weak energy supplies weak derivatives. -/
theorem exists_gradient_of_weakEnergy_lt_top {f : ActualPDE.Surface Γ → ℂ}
    (hE : weakEnergy Γ f < ⊤) : ∃ gx gy, IsWeakGradient Γ f gx gy := by
  by_contra! h
  have he : weakEnergy Γ f = ⊤ := by
    apply top_unique
    exact le_iInf fun gx => le_iInf fun gy => le_iInf fun hg => (h gx gy hg).elim
  exact hE.ne he

/-- The same-source weak product extends by zero from strictly inside the
compact core at circumference b/2. The two inequalities isolate precisely
the mass loss and energy cost controlled by the angular estimate. -/
theorem exists_original_weak_core_cutoff : ∃ B : ℝ, 0 < B ∧ ∀
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ],
    OrbitSurface.area Δ univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    ∀ (f : ActualPDE.Surface Δ → ℂ), MemLp f 2 (ActualPDE.surfaceArea Δ) →
      weakEnergy Δ f < ⊤ →
    let T := parabolicThinPart Δ (circumferenceDepth b)
    let M := deepParabolicTruncation Δ (circumferenceDepth (b / 2))
    ∃ v : ActualPDE.Surface Δ → ℂ, MemLp v 2 (ActualPDE.surfaceArea Δ) ∧
      HasCompactSupport v ∧ tsupport v ⊆ interior M ∧
      squareMass f univ ≤ squareMass v univ + squareMass f T ∧
      weakEnergy Δ v ≤ 2 * weakEnergy Δ f + ENNReal.ofReal (2 * B ^ 2) * squareMass f T := by
  obtain ⟨B, hB, hcut⟩ := exists_original_cusp_cutoff
  refine ⟨B, hB, ?_⟩
  intro Δ hdis hfree hfinite b hb hsmall f hf hE
  dsimp only
  obtain ⟨χ, q, hχ, hχbounds, hχone, hc, hχsupp, hq, hqproj, hderiv⟩ :=
    hcut Δ hfinite b hb hsmall
  obtain ⟨gx, gy, hg⟩ := exists_gradient_of_weakEnergy_lt_top hE
  have hT := (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Δ
    (circumferenceDepth b)).measurableSet
  obtain ⟨hv, hmass, henergy⟩ := weak_cutoff_mass_energy _ hT χ hχ.measurable hχbounds hχone
    q hq hqproj B hderiv hf hg
  let χC : ActualPDE.Surface Δ → ℂ := fun x => χ x
  have hχC : HasCompactSupport χC := hc.comp_left Complex.ofReal_zero
  have hχCsub : tsupport χC ⊆ tsupport χ := by
    apply closure_mono
    intro x hx hx0
    apply hx
    change (χ x : ℂ) = 0
    exact_mod_cast hx0
  refine ⟨fun x => f x * χC x, hv, hχC.mul_left, ?_, hmass, henergy⟩
  exact tsupport_mul_subset_right.trans (hχCsub.trans hχsupp)

end WP.V5.Stage1.DenseCuspZero
