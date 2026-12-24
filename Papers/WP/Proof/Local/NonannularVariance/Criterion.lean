import Mathlib.Probability.Moments.Variance

/-! The exact coefficient-one second-moment criterion, for the ordinary
varying probability spaces actually used by the source sequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
universe u
namespace WP.V5.Stage1.NonannularVariance

theorem centered_square_tendsto_zero_of_second_moment
    {X : ℕ→Type u} [∀m,MeasurableSpace (X m)]
    (mu : ∀m,Measure (X m)) [∀m,IsProbabilityMeasure (mu m)]
    (v : ∀m,X m→ℝ) (ell : ℝ)
    (hMem : ∀ᶠm in atTop,MemLp (v m) 2 (mu m))
    (hmean : Tendsto (fun m=>∫x,v m x ∂mu m) atTop (𝓝 ell))
    (hsecond : ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∫x,(v m x)^2 ∂mu m)≤ell^2+eps) :
    Tendsto (fun m=>∫x,(v m x-∫y,v m y ∂mu m)^2 ∂mu m) atTop (𝓝 (0 : ℝ)):=by
  have hsquare:=hmean.pow 2
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  have heps3 : 0<eps/3:=by positivity
  filter_upwards [hMem,hsecond (eps/3) heps3,
    (Metric.tendsto_nhds.mp hsquare) (eps/3) heps3] with m hm h2 hmean2
  have hnonneg : 0≤∫x,(v m x-∫y,v m y ∂mu m)^2 ∂mu m:=
    integral_nonneg (fun _=>sq_nonneg _)
  have hvar : (∫x,(v m x-∫y,v m y ∂mu m)^2 ∂mu m)=
      (∫x,(v m x)^2 ∂mu m)-(∫x,v m x ∂mu m)^2:=by
    rw [←ProbabilityTheory.variance_eq_integral hm.aemeasurable,
      ProbabilityTheory.variance_eq_sub hm]
    rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg,hvar]
  rw [Real.dist_eq,abs_lt] at hmean2
  linarith

end WP.V5.Stage1.NonannularVariance
