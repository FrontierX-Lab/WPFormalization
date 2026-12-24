import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreHarmonicPotential

/-! In a local frame of constant norm, a nonvanishing holomorphic
section does not contribute either density to the fibre energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {z : ℂ} {f : ℂ → ℝ} {g : ℂ → ℂ}

theorem log_unit (hg : AnalyticAt ℂ g z) (hn : g z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, f w = Real.log (Complex.normSq (g w))) :
    HarmonicAt f z := by
  have h := hg.harmonicAt_log_norm hn
  apply (harmonicAt_congr_nhds (f₂ := (fun w => Real.log ‖g w‖) +
    (fun w => Real.log ‖g w‖)) _).mpr (h.add h)
  filter_upwards [he] with w hw
  simp [hw, Complex.normSq_eq_norm_sq, Real.log_pow, two_mul]

def FlatAt (Ω t : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ (m : ℂ → ℝ) (c : ℝ) (v : ℂ → ℂ), ContDiff ℝ ∞ m ∧
    Ω z = Plane.dd m z ∧ m =ᶠ[𝓝 z] (fun _ => c) ∧ AnalyticAt ℂ v z ∧ v z ≠ 0 ∧
    ∀ᶠ w in 𝓝 z, t w - m w = Real.log (Complex.normSq (v w))

theorem FlatAt.zero {Ω : ℂ → ℝ} (h : FlatAt Ω f z) (hf : ContDiff ℝ ∞ f) :
    Ω z = 0 ∧ hessian Radial.J f 1 Complex.I z = 0 := by
  obtain ⟨m, c, v, hm, e, he, hv, hn, hh⟩ := h
  have h₀ := Plane.harmonic hm ((harmonicAt_congr_nhds he).mpr (harmonicAt_const c))
  have h₁ := Plane.harmonic (f := f - m) (hf.sub hm) (log_unit hv hn hh)
  rw [Plane.sub hf hm, h₀, sub_zero] at h₁
  exact ⟨e.trans h₀, h₁⟩

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
