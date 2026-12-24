import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.ChartSpeed

/-! Read the actual global C¹ curve speed in any chart through which
the curve passes. The curve can leave this chart outside the segment. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

section

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The intrinsic curve speed is read in any preferred chart through the
point. This proof works for any countable covering by the original charts. -/
theorem filled_curve_speed_readout
    (A : CountableAtlas (FilledPoint Γ)) (w : AtlasWeight (FilledPoint Γ) A)
    (coeff : FilledPoint Γ → ℂ → ℝ)
    (hData : ∀ i, ∃ p : FilledPoint Γ,
      A.chart i = chartAt ℂ p ∧ w.weight i = coeff p)
    (hPositive : ∀ (p : FilledPoint Γ) (z : ℂ), z ∈ (chartAt ℂ p).target → 0 < coeff p z)
    (hTransition : ∀ (p q : FilledPoint Γ) (z : ℂ),
      z ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ q)).source →
      coeff p z = coeff q ((chartAt ℂ q) ((chartAt ℂ p).symm z)) *
        ‖deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) z‖^2)
    (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ)
    (p : FilledPoint Γ) (t : ℝ) (ht : γ t ∈ (chartAt ℂ p).source) :
    ContDiffAt ℝ 1 ((chartAt ℂ p) ∘ γ) t ∧
      curveSpeed w γ t = Real.sqrt (coeff p (chartAt ℂ p (γ t))) *
        ‖fderiv ℝ ((chartAt ℂ p) ∘ γ) t 1‖ := by
  let i := chartIndex A (γ t)
  obtain ⟨q,hChart,hWeight⟩ := hData i
  let f := (chartAt ℂ q) ∘ γ
  let g := (chartAt ℂ q).symm.trans (chartAt ℂ p)
  let H : ℝ → ℂ := (chartAt ℂ p) ∘ γ
  have hq : γ t ∈ (chartAt ℂ q).source := by
    have h := chartIndex_mem A (γ t)
    rw [hChart] at h
    exact h
  have hNear : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt ℂ q).source :=
    hγ.1.continuousAt.eventually ((chartAt ℂ q).open_source.mem_nhds hq)
  have hEq : H =ᶠ[𝓝 t] g ∘ f := by
    filter_upwards [hNear] with s hs
    change chartAt ℂ p (γ s) =
      chartAt ℂ p ((chartAt ℂ q).symm (chartAt ℂ q (γ s)))
    rw [(chartAt ℂ q).left_inv hs]
  have hg : f t ∈ g.source := ⟨(chartAt ℂ q).map_source hq, by
    change (chartAt ℂ q).symm (chartAt ℂ q (γ t)) ∈ (chartAt ℂ p).source
    rwa [(chartAt ℂ q).left_inv hq]⟩
  have hf : ContDiffAt ℝ 1 f t := by
    have hi := hγ.2 i
    rw [hChart] at hi
    exact hi.contDiffAt hNear
  have hgOn : ContDiffOn ℂ 1 (g : ℂ → ℂ) g.source :=
    (filled_transition Γ (chartAt ℂ q) (chartAt ℂ p)
      (chart_mem_atlas ℂ q) (chart_mem_atlas ℂ p)).of_le (by simp)
  have hgDiff := hgOn.contDiffAt (g.open_source.mem_nhds hg)
  have hgReal := (hgOn.restrict_scalars ℝ).contDiffAt (g.open_source.mem_nhds hg)
  have hpDiff : ContDiffAt ℝ 1 H t := (hgReal.comp t hf).congr_of_eventuallyEq hEq
  have hd := ((hgDiff.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
    ((hf.differentiableAt (by simp)).hasFDerivAt)
  have hRead : fderiv ℝ H t 1 = deriv g (f t) * fderiv ℝ f t 1 := by
    rw [hEq.fderiv_eq, hd.fderiv]
    change fderiv ℝ f t 1 * deriv g (f t) = _
    exact mul_comm _ _
  have hG : g (f t) = H t := (hEq.self_of_nhds).symm
  have hCoef := hTransition q p (f t) hg
  change coeff q (f t) =
    coeff p (g (f t)) * ‖deriv g (f t)‖ ^ 2 at hCoef
  rw [hG] at hCoef
  have hQ : 0 < coeff q (f t) :=
    hPositive q _ ((chartAt ℂ q).map_source hq)
  have hP : 0 < coeff p (H t) :=
    hPositive p _ ((chartAt ℂ p).map_source ht)
  have hRoot : Real.sqrt (coeff p (H t)) * ‖deriv g (f t)‖ =
      Real.sqrt (coeff q (f t)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]
    exact hCoef.symm
  refine ⟨hpDiff, ?_⟩
  unfold curveSpeed coordinateSpeed
  change Real.sqrt (w.weight i ((A.chart i) (γ t))) * ‖fderiv ℝ ((A.chart i) ∘ γ) t 1‖ = _
  rw [hChart,hWeight]
  change Real.sqrt (coeff q (f t)) * ‖fderiv ℝ f t 1‖ =
    Real.sqrt (coeff p (H t)) * ‖fderiv ℝ H t 1‖
  rw [hRead, norm_mul, ← mul_assoc, hRoot]

end

/-- The actual C¹ curve speed is measured by the unmodified preferred
chart and its original filled coefficient at each point in its source. -/
theorem original_curve_speed_readout
    (γ : ℝ → FilledPoint C.lift.group) (hγ : IsC1Curve (actualAtlas C) γ)
    (p : FilledPoint C.lift.group) (t : ℝ) (ht : γ t ∈ (chartAt ℂ p).source) :
    ContDiffAt ℝ 1 ((chartAt ℂ p) ∘ γ) t ∧
      curveSpeed (actualWeight C) γ t =
        Real.sqrt (pointCoefficient C p (chartAt ℂ p (γ t))) *
          ‖fderiv ℝ ((chartAt ℂ p) ∘ γ) t 1‖ :=
  filled_curve_speed_readout C.lift.group (actualAtlas C) (actualWeight C)
    (pointCoefficient C) (fun i => ⟨chartBase C i,rfl,rfl⟩)
    (pointCoefficient_positive C) (pointCoefficient_transition C) γ hγ p t ht

end WP.V5.Spectral.UniformInjectivityPath
