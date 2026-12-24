import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelModalResidual
import Papers.WP.Proof.Spectral.Funnel.Energy.ModeCutoffCommutator
import Papers.WP.Proof.Spectral.Funnel.Energy.CompactFunnelCut
import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2CoefficientContinuity

/-! The actual descended surface differential and the conjugated radial
operator have the same modal residual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups _root_.Topology ComplexConjugate

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem coefficient_real_smul (f : ℝ → ℂ) (c : ℝ) (m : ℤ) :
    actualCircleCoefficient (fun t => c • f t) m = c • actualCircleCoefficient f m := by
  simp only [actualCircleCoefficient, Complex.real_smul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

private theorem memLp_angular_slice {f : ℝ → ℂ} (h : Continuous f) :
    MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    ((h.norm.pow 2).intervalIntegrable 0 1).1

/-- The literal positive Laplacian on the quotient projects to the exact
radial residual, including the physical density and the eigenvalue shift. -/
theorem actual_surface_residual_mode
    (w : ActualPDE.Surface Γ → ℂ) (hw : ActualPDE.IsSmoothSquareIntegrable Γ w)
    (d : ActualPDE.Surface Γ → ℂ)
    (hd : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = d (OrbitSurface.projection Γ z))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (k : ℝ) (m : ℤ) (r : ℝ) :
    let s := translationLength (γ : SL(2, ℝ))
    let f := complexConjugatedFermiPullback Γ w (conjugator γ hγ) s
    let g := complexConjugatedFermiPullback Γ (fun x => d x - (1/4-k^2 : ℝ) • w x)
      (conjugator γ hγ) s
    let b := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient f m x
    let q := k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh r ^ 2
    Real.sqrt (s * Real.cosh r) • actualRadialCoefficient g m r =
      -deriv (deriv b) r + q • b r := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let f := complexConjugatedFermiPullback Γ w A s
  let D := complexConjugatedFermiPullback Γ d A s
  let a := actualRadialCoefficient f m
  let β : ℝ := 1/4-k^2
  have hs : 0 < s := translationLength_pos _ hγ
  obtain ⟨hf, hF⟩ := actual_fermi_laplacian_expression Γ w hw A s hs
  change ContDiff ℝ (⊤ : ℕ∞) f at hf
  have hPeriod := actual_quotient_Fermi_periodic Γ w γ hγ r
  have hD (t : ℝ) :
      D (r, t) = -(radialPartial (radialPartial f) (r, t) +
        (Real.sinh r / Real.cosh r) • radialPartial f (r, t) +
        ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial f) (r, t)) := by
    have h := hF r t
    rw [hd] at h
    exact h
  have hD_cont : Continuous (fun t => D (r,t)) := by
    simp only [hD]
    have hRad (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
        ContDiff ℝ (⊤ : ℕ∞) (radialPartial g) := (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hAng (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
        ContDiff ℝ (⊤ : ℕ∞) (angularPartial g) := (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have hCurve : Continuous (fun t : ℝ => (r, t)) := continuous_const.prodMk continuous_id
    exact (((((hRad _ (hRad f hf)).continuous.comp hCurve).add
      (((hRad f hf).continuous.comp hCurve).const_smul (Real.sinh r / Real.cosh r))).add
      (((hAng _ (hAng f hf)).continuous.comp hCurve).const_smul ((s * Real.cosh r) ^ 2)⁻¹))).neg
  have hβ_cont : Continuous (fun t => β • f (r,t)) :=
    (hf.continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (r,t)))).const_smul β
  have hCoeff := positive_fermi_laplacian_coefficient s f hf m r hPeriod
  dsimp only at hCoeff
  rw [← funext hD] at hCoeff
  have ha1 : Differentiable ℝ a :=
    (contDiff_actualRadialCoefficient f (hf.of_le (by simp)) m).differentiable (by simp)
  have ha' : deriv a = actualRadialCoefficient (radialPartial f) m := by
    funext t
    exact (hasDerivAt_actualRadialCoefficient f (hf.of_le (by simp)) m t).deriv
  have haa : Differentiable ℝ (deriv a) := by
    rw [ha']
    have hr : ContDiff ℝ 1 (radialPartial f) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    exact (contDiff_actualRadialCoefficient _ hr m).differentiable (by simp)
  have hConj := radial_funnel_conjugation s k hs m a ha1 haa r
  dsimp only at hConj
  rw [hConj]
  change _ • actualCircleCoefficient (fun t => D (r,t) - β • f (r,t)) m = _
  rw [show (fun t => D (r,t) - β • f (r,t)) = (fun t => D (r,t)) - (fun t => β • f (r,t)) from rfl,
    actualCircleCoefficient_sub_L2 _ _ (memLp_angular_slice hD_cont) (memLp_angular_slice hβ_cont),
    coefficient_real_smul, hCoeff]
  change _ • (-deriv (deriv a) r - _ • deriv a r + _ • a r - β • a r) = _
  rw [add_sub_assoc, ← sub_smul]

/-- Compact bands on the actual funnel have the genuine graph pair whose
surface residual has the exact cutoff commutator in every physical mode. -/
theorem actual_compact_funnel_band_graph_residual_modes
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (a c : ℝ) (ha : 0 < a)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hZero : ∀ r ∉ Icc a c, ψ r = 0)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (γ : SL(2, ℝ))
    let A := conjugator γ hγ
    let w (x : ActualPDE.Surface Γ) := (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
    let f := complexConjugatedFermiPullback Γ u A s
    let b (m : ℤ) (r : ℝ) := Real.sqrt (s * Real.cosh r) • actualRadialCoefficient f m r
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w,
      ∃ d : ActualPDE.Surface Γ → ℂ, ∃ hd : MemLp d 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = d (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hd.toLp d) ∈ ActualOperator.compactCorePairs Γ ∧
        tsupport w ⊆ OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
          (Icc a c ×ˢ Icc (0 : ℝ) 1)) ∧
        ∀ (m : ℤ) (r : ℝ), 0 < r →
          let g := complexConjugatedFermiPullback Γ (fun x => d x - (1/4-k^2 : ℝ) • w x) A s
          Real.sqrt (s * Real.cosh r) • actualRadialCoefficient g m r =
            -deriv (deriv ψ) r • b m r - (2 * deriv ψ r) • deriv (b m) r := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let w (x : ActualPDE.Surface Γ) :=
    (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
  let f := complexConjugatedFermiPullback Γ u A s
  let F := complexConjugatedFermiPullback Γ w A s
  obtain ⟨hw,d,hd,hdeq,hgraph,hSupport⟩ :=
    actual_compact_funnel_band_graph_pair_supported Γ u hu.1 γ hγ a c ha ψ hψ hZero hinj
  refine ⟨hw,d,hd,hdeq,hgraph,hSupport,fun m r hr => ?_⟩
  have hCoeff := actual_surface_residual_mode Γ w hw d hdeq γ hγ k m r
  dsimp only at hCoeff
  rw [hCoeff]
  let b (x : ℝ) := Real.sqrt (s * Real.cosh x) • actualRadialCoefficient f m x
  let B (x : ℝ) := Real.sqrt (s * Real.cosh x) • actualRadialCoefficient F m x
  have hEq (x : ℝ) (hx : 0 < x) : B x = ψ x • b x := by
    have hPull (t : ℝ) : F (x,t) = ψ x • f (x,t) := by
      let z := A • fermiPoint x (s * t)
      have he : (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 = x := by
        change (axialFermiChart (γ : SL(2, ℝ)) hγ (conjugator γ hγ • fermiPoint x (s * t))).1 = x
        exact congrArg Prod.fst (axialFermiChart_frame (γ : SL(2, ℝ)) hγ (x,t))
      have h := actualFunnelRadialCutoff_pullback Γ γ hγ (fun y => 1 - ψ y) hinj z (he ▸ hx)
      rw [he] at h
      change (1 - actualFunnelRadialCutoff Γ γ hγ (fun y => 1 - ψ y) (OrbitSurface.projection Γ z)) •
        u (OrbitSurface.projection Γ z) = ψ x • u (OrbitSurface.projection Γ z)
      rw [h]
      simp
    change Real.sqrt (s * Real.cosh x) • actualCircleCoefficient (fun t => F (x,t)) m =
      ψ x • (Real.sqrt (s * Real.cosh x) • actualCircleCoefficient (fun t => f (x,t)) m)
    rw [funext hPull, coefficient_real_smul, smul_comm]
  have hGerm : B =ᶠ[𝓝 r] fun x => ψ x • b x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact hEq x hx
  change -deriv (deriv B) r + _ • B r =
    -deriv (deriv ψ) r • b r - (2 * deriv ψ r) • deriv b r
  rw [hGerm.deriv.deriv.self_of_nhds, hGerm.self_of_nhds]
  exact actual_mode_cutoff_commutator Γ u k hu γ hγ ψ (hψ.of_le (by simp)) m r

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Continuity of the actual physical pullback of a continuous raw state. -/
theorem continuous_actual_fermi_pullback
    (u : ActualPDE.Surface Γ → ℂ) (hu : Continuous u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    Continuous (complexConjugatedFermiPullback Γ u (conjugator γ hγ)
      (translationLength (γ : SL(2, ℝ)))) := by
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  have he : complexConjugatedFermiPullback Γ u (conjugator γ hγ) (translationLength (γ : SL(2, ℝ))) =
      u ∘ OrbitSurface.projection Γ ∘ e := by
    funext p
    have hp : e p = conjugator γ hγ • fermiPoint p.1 (translationLength (γ : SL(2, ℝ))*p.2) := by
      let F := axialFermiChart (γ : SL(2, ℝ)) hγ
      apply F.injective
      change F (F.symm p) = F _
      rw [F.apply_symm_apply]
      exact (axialFermiChart_frame (γ : SL(2, ℝ)) hγ p).symm
    simp only [Function.comp_apply, hp]
    rfl
  rw [he]
  exact hu.comp ((OrbitSurface.continuous_projection Γ).comp e.continuous)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Multiplication by the real radial cutoff has its literal coefficient on
every physical circle. -/
theorem actual_radial_cutoff_coefficient
    (u : ActualPDE.Surface Γ → ℂ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (χ : ℝ → ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (m : ℤ) (r : ℝ) (hr : 0 < r) :
    let s := translationLength (γ : SL(2, ℝ))
    let A := conjugator γ hγ
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    actualRadialCoefficient (complexConjugatedFermiPullback Γ w A s) m r =
      χ r • actualRadialCoefficient (complexConjugatedFermiPullback Γ u A s) m r := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let v := complexConjugatedFermiPullback Γ u A s
  let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
  let V := complexConjugatedFermiPullback Γ w A s
  have hPull (t : ℝ) : V (r,t) = χ r • v (r,t) := by
    let z := A • fermiPoint r (s * t)
    have he : (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 = r :=
      congrArg Prod.fst (axialFermiChart_frame (γ : SL(2, ℝ)) hγ (r,t))
    have h := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj z (he ▸ hr)
    rw [he] at h
    change actualFunnelRadialCutoff Γ γ hγ χ (OrbitSurface.projection Γ z) •
      u (OrbitSurface.projection Γ z) = χ r • u (OrbitSurface.projection Γ z)
    rw [h]
  change actualCircleCoefficient (fun t => V (r,t)) m =
    χ r • actualCircleCoefficient (fun t => v (r,t)) m
  rw [funext hPull, coefficient_real_smul]

/-- The genuine differential commutator of a radial cutoff, projected onto
all actual physical modes. No eigenvalue equation is needed. -/
theorem actual_graph_radial_cutoff_commutator_mode
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hw : ActualPDE.IsSmoothSquareIntegrable Γ (fun x => actualFunnelRadialCutoff Γ γ hγ χ x • u x))
    (d dχ : ActualPDE.Surface Γ → ℂ)
    (hd : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = d (OrbitSurface.projection Γ z))
    (hdχ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ
      (fun x => actualFunnelRadialCutoff Γ γ hγ χ x • u x) z = dχ (OrbitSurface.projection Γ z))
    (m : ℤ) (r : ℝ) (hr : 0 < r) :
    let s := translationLength (γ : SL(2, ℝ))
    let A := conjugator γ hγ
    let v := complexConjugatedFermiPullback Γ u A s
    let f := fun x => dχ x - actualFunnelRadialCutoff Γ γ hγ χ x • d x
    let F := complexConjugatedFermiPullback Γ f A s
    let b (x : ℝ) := Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
    Real.sqrt (s * Real.cosh r) • actualRadialCoefficient F m r =
      -deriv (deriv χ) r • b r - (2 * deriv χ r) • deriv b r := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
  let b (x : ℝ) := Real.sqrt (s * Real.cosh x) • actualRadialCoefficient
    (complexConjugatedFermiPullback Γ u A s) m x
  let B (x : ℝ) := Real.sqrt (s * Real.cosh x) • actualRadialCoefficient
    (complexConjugatedFermiPullback Γ w A s) m x
  let q := (1/2 : ℝ)^2 + (1/4 + 4*Real.pi^2*(m:ℝ)^2/s^2)/Real.cosh r^2
  let d₀ := complexConjugatedFermiPullback Γ d A s
  let d₁ := complexConjugatedFermiPullback Γ dχ A s
  let dc (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • d x
  let D := complexConjugatedFermiPullback Γ dc A s
  have hD₀ := actual_surface_residual_mode Γ u hu d hd γ hγ (1/2) m r
  have hD₁ := actual_surface_residual_mode Γ w hw dχ hdχ γ hγ (1/2) m r
  dsimp only at hD₀ hD₁
  simp only [show (1/4-(1/2)^2 : ℝ) = 0 by norm_num, zero_smul, sub_zero] at hD₀ hD₁
  change Real.sqrt (s * Real.cosh r) • actualRadialCoefficient d₀ m r = -deriv (deriv b) r + q • b r at hD₀
  change Real.sqrt (s * Real.cosh r) • actualRadialCoefficient d₁ m r = -deriv (deriv B) r + q • B r at hD₁
  have hs : 0 < s := translationLength_pos _ hγ
  have hb := conjugated_mode_contDiff_two s hs _ (actual_fermi_laplacian_expression Γ u hu A s hs).1 m
  have hBgerm : B =ᶠ[𝓝 r] fun x => χ x • b x := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    dsimp only [B,b]
    rw [actual_radial_cutoff_coefficient Γ u γ hγ χ hinj m x hx, smul_comm]
  have hContinuousComp (f : ActualPDE.Surface Γ → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable Γ f)
      (g : ActualPDE.Surface Γ → ℂ)
      (he : ∀ z, ActualPDE.positiveHyperbolicExpression Γ f z = g (OrbitSurface.projection Γ z)) :
      Continuous (complexConjugatedFermiPullback Γ g A s) := by
    apply continuous_actual_fermi_pullback Γ g ?_ γ hγ
    apply (OrbitSurface.continuous_iff Γ g).mpr
    simpa only [Function.comp_def, ← he] using
      WP.V5.Stage1.MarkedQuotientTransport.actual_positive_expression_continuous Γ f hf.1
  have h0 := hContinuousComp u hu d hd
  have h1 := hContinuousComp w hw dχ hdχ
  have hrC : Continuous (fun t : ℝ => (r,t)) := continuous_const.prodMk continuous_id
  have hχd (t : ℝ) : D (r,t) = χ r • d₀ (r,t) := by
    let z := A • fermiPoint r (s*t)
    have he : (axialFermiChart (γ : SL(2, ℝ)) hγ z).1 = r :=
      congrArg Prod.fst (axialFermiChart_frame (γ : SL(2, ℝ)) hγ (r,t))
    have h := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj z (he ▸ hr)
    rw [he] at h
    change actualFunnelRadialCutoff Γ γ hγ χ (OrbitSurface.projection Γ z) • d (OrbitSurface.projection Γ z) =
      χ r • d (OrbitSurface.projection Γ z)
    rw [h]
  have h2 : Continuous (fun t => D (r,t)) := by
    rw [funext hχd]
    exact (h0.comp hrC).const_smul (χ r)
  have hDiff := actualCircleCoefficient_sub_L2 (fun t => d₁ (r,t)) (fun t => D (r,t))
    (memLp_angular_slice (h1.comp hrC)) (memLp_angular_slice h2) m
  change Real.sqrt (s * Real.cosh r) • actualCircleCoefficient
    ((fun t => d₁ (r,t)) - (fun t => D (r,t))) m = _
  rw [hDiff]
  change Real.sqrt (s * Real.cosh r) •
    (actualRadialCoefficient d₁ m r - actualRadialCoefficient D m r) = _
  have hScale : Real.sqrt (s * Real.cosh r) • actualRadialCoefficient D m r =
      χ r • (Real.sqrt (s * Real.cosh r) • actualRadialCoefficient d₀ m r) := by
    rw [actual_radial_cutoff_coefficient Γ d γ hγ χ hinj m r hr, smul_comm]
  rw [smul_sub, hD₁, hScale, hD₀, hBgerm.deriv.deriv.self_of_nhds, hBgerm.self_of_nhds]
  exact radial_operator_cutoff_commutator b hb χ hχ q r

end WP.V5.Spectral.FunnelModes
