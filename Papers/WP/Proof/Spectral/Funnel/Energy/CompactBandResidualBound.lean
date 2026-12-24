import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceModalResidual
import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceTailParseval
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSlice

/-! The modal cutoff bound holds in the true quotient area norm for
compactly supported physical bands. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.MarkedQuotientTransport
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The compactly supported physical band and its actual graph image satisfy
the squared quotient residual bound, with all frequencies and the true area. -/
theorem actual_compact_funnel_band_residual_bound_supported
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R l T C : ℝ) (hl : 0 < l) (hR : l ≤ R)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hZero : ∀ r ∉ Icc R T, ψ r = 0)
    (hψ1 : ∀ r ≥ R, |deriv ψ r| ≤ C * l⁻¹)
    (hψ2 : ∀ r ≥ R, |deriv (deriv ψ) r| ≤ C * l⁻¹ ^ 2)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let w (x : ActualPDE.Surface Γ) := (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w,
      ∃ d : ActualPDE.Surface Γ → ℂ, ∃ hd : MemLp d 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = d (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hd.toLp d) ∈ ActualOperator.compactCorePairs Γ ∧
        (∀ x ∉ (OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
          (Ici R ×ˢ Ico (0 : ℝ) 1))), d x - (1/4-k^2 : ℝ) • w x = 0) ∧
        (∫ z, ‖d z - (1/4-k^2 : ℝ) • w z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
          10 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2 * k * (R-l)) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let β : ℝ := 1/4-k^2
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let w (x : ActualPDE.Surface Γ) :=
    (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let K := OrbitSurface.projection Γ '' (e '' (Icc R T ×ˢ Icc (0 : ℝ) 1))
  let B := OrbitSurface.projection Γ '' (e '' (Ici R ×ˢ Ico (0 : ℝ) 1))
  let O := OrbitSurface.projection Γ '' (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1))
  have hR0 : 0 < R := hl.trans_le hR
  obtain ⟨hw, d, hd, hDiff, hGraph, hSupp, hModes⟩ :=
    actual_compact_funnel_band_graph_residual_modes Γ u k hu γ hγ R T hR0 ψ hψ hZero hinj
  refine ⟨hw, d, hd, hDiff, hGraph, ?_⟩
  let z (x : ActualPDE.Surface Γ) := d x - β • w x
  have hZ : MemLp z 2 (OrbitSurface.area Γ) := hd.sub (hw.2.const_smul β)
  have hK : K ⊆ B := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp1 : R ≤ p.1 := hp.1.1
    rcases hp.2.2.lt_or_eq with hlt | heq
    · exact ⟨e p, ⟨p, ⟨hp1, hp.2.1, hlt⟩, rfl⟩, rfl⟩
    · have hOne : e p = γ • e (p.1,0) := by
        let E := axialFermiChart (γ : SL(2, ℝ)) hγ
        apply E.injective
        change E (E.symm p) = E ((γ : SL(2, ℝ)) • E.symm (p.1,0))
        have hPow := axialFermiChart_zpow (γ : SL(2, ℝ)) hγ 1 (E.symm (p.1, 0))
        change E ((γ : SL(2, ℝ)) ^ (1 : ℤ) • E.symm (p.1,0)) =
          ((E (E.symm (p.1,0))).1, (E (E.symm (p.1,0))).2 + ((1 : ℤ) : ℝ)) at hPow
        simp only [zpow_one, Int.cast_one, E.apply_symm_apply, zero_add] at hPow
        rw [E.apply_symm_apply]
        exact (show p = (p.1,1) from Prod.ext rfl heq).trans hPow.symm
      refine ⟨e (p.1,0), ⟨(p.1,0), ⟨hp1, le_rfl, zero_lt_one⟩, rfl⟩, ?_⟩
      rw [hOne, OrbitSurface.projection_smul]
  have hZ0 (x : ActualPDE.Surface Γ) (hx : x ∉ B) : z x = 0 := by
    obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective Γ x
    have hy : OrbitSurface.projection Γ y ∉ tsupport w := fun h => hx (hK (hSupp h))
    have hd0 := positive_expression_off_support Γ w y hy
    rw [hDiff y] at hd0
    have hw0 : w (OrbitSurface.projection Γ y) = 0 := by
      by_contra h
      exact hy (subset_closure h)
    simp [z, hd0, hw0]
  refine ⟨hZ0, ?_⟩
  have hB : MeasurableSet B := by
    have he : MeasurableSet (e '' (Ici R ×ˢ Ico (0 : ℝ) 1)) :=
      e.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ici.prod measurableSet_Ico)
    exact he.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn
      (hinj.mono (image_mono (prod_mono (fun r hr => hR0.trans_le hr) (Subset.refl _))))
  have hZeq : (∫ x, ‖z x‖ ^ 2 ∂OrbitSurface.area Γ) =
      ∫ x in O, ‖z x‖ ^ 2 ∂OrbitSurface.area Γ := by
    rw [← setIntegral_congr_set (actual_fermi_closed_tail_ae_eq Γ γ hγ R), ← integral_indicator hB]
    congr 1
    funext x
    by_cases hx : x ∈ B
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, hZ0 x hx, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hs : 0 < s := translationLength_pos _ hγ
  let F := complexConjugatedFermiPullback Γ w A s
  let D := complexConjugatedFermiPullback Γ d A s
  have hF := (actual_fermi_laplacian_expression Γ w hw A s hs).1
  change ContDiff ℝ (⊤ : ℕ∞) F at hF
  have hdCont : Continuous d := by
    apply (OrbitSurface.continuous_iff Γ d).mpr
    simpa only [Function.comp_def, ← hDiff] using actual_positive_expression_continuous Γ w hw.1
  have hDcont : Continuous D := by
    have hEq : D = d ∘ OrbitSurface.projection Γ ∘ e := by
      funext p
      have he : e p = A • fermiPoint p.1 (s * p.2) := by
        let E := axialFermiChart (γ : SL(2, ℝ)) hγ
        apply E.injective
        change E (E.symm p) = E (A • fermiPoint p.1 (s * p.2))
        rw [E.apply_symm_apply]
        exact (axialFermiChart_frame (γ : SL(2, ℝ)) hγ p).symm
      simp only [Function.comp_apply, he]
      rfl
    rw [hEq]
    exact hdCont.comp ((OrbitSurface.continuous_projection Γ).comp e.continuous)
  have hZcont : Continuous (complexConjugatedFermiPullback Γ z A s) :=
    hDcont.sub (hF.continuous.const_smul β)
  have hinjR := hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi hR0.le) (Subset.refl _)))
  have hP := actual_fermi_tail_squared_norm_parseval Γ z hZ γ hγ R hinjR hZcont
  rw [hZeq, ← hP.tsum_eq]
  let v := complexConjugatedFermiPullback Γ u A s
  let b (m : ℤ) (r : ℝ) := Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
  let q (m : ℤ) (r : ℝ) :=
    k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh r ^ 2
  let bc (m : ℤ) (r : ℝ) := ψ r • b m r
  let E (m : ℤ) := ∫ r in Ici R, ‖-deriv (deriv (bc m)) r + q m r • bc m r‖ ^ 2
  have he (m : ℤ) :
      (∫ r in Ioi R, ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient
        (complexConjugatedFermiPullback Γ z A s) m r‖ ^ 2) = E m := by
    dsimp only [E]
    rw [integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) ((hModes m r (hR0.trans hr)).trans
      (actual_mode_cutoff_commutator Γ u k hu γ hγ ψ (hψ.of_le (by simp)) m r).symm)
  change (∑' m : ℤ, ∫ r in Ioi R, ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient
    (complexConjugatedFermiPullback Γ z A s) m r‖ ^ 2) ≤ _
  simp only [he]
  exact (actual_funnel_modal_cutoff_residual Γ u k hk hu γ hγ R l C hl hR ψ
    (hψ.of_le (by simp)) hψ1 hψ2 hinj).2

theorem actual_compact_funnel_band_residual_bound
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R l T C : ℝ) (hl : 0 < l) (hR : l ≤ R)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hZero : ∀ r ∉ Icc R T, ψ r = 0)
    (hψ1 : ∀ r ≥ R, |deriv ψ r| ≤ C * l⁻¹)
    (hψ2 : ∀ r ≥ R, |deriv (deriv ψ) r| ≤ C * l⁻¹ ^ 2)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let w (x : ActualPDE.Surface Γ) := (1 - actualFunnelRadialCutoff Γ γ hγ (fun r => 1 - ψ r) x) • u x
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w,
      ∃ d : ActualPDE.Surface Γ → ℂ, ∃ hd : MemLp d 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = d (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hd.toLp d) ∈ ActualOperator.compactCorePairs Γ ∧
        (∫ z, ‖d z - (1/4-k^2 : ℝ) • w z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
          10 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2 * k * (R-l)) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  obtain ⟨hw,d,hd,hDiff,hGraph,_,hBound⟩ :=
    actual_compact_funnel_band_residual_bound_supported Γ u k hk hu γ hγ R l T C hl hR
      ψ hψ hZero hψ1 hψ2 hinj
  exact ⟨hw,d,hd,hDiff,hGraph,hBound⟩

end WP.V5.Spectral.FunnelModes
