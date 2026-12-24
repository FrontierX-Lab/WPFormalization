import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLogFrame

/-! Vertical flatness for weighted averages of logarithmic norms in local holomorphic frames. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral.Relative

namespace LogFrame

variable {m f : ℂ → ℝ} {z : ℂ} {η : ℝ → ℝ} {Ω : ℂ → ℝ}

theorem with_unit (h : LogFrame m z) {v : ℂ → ℂ} (hv : AnalyticAt ℂ v z) (hn : v z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, f w = m w + Real.log (Complex.normSq (v w))) :
    LogFrame f z := by
  have h₀ : LogFrame (fun w => Real.log (Complex.normSq (v w))) z :=
    of_unit hv hn (Eventually.of_forall fun _ => rfl)
  exact (h.add h₀).congr he

theorem average {ι : Type} [Fintype ι] (a c : ι → ℝ) (v : ι → ℂ → ℂ)
    (hv : ∀ i, AnalyticAt ℂ (v i) z) (hn : ∀ i, v i z ≠ 0)
    (hm : ∀ᶠ w in 𝓝 z,
      m w = ∑ i, a i * (c i + Real.log (Complex.normSq (v i w)))) :
    LogFrame m z := by
  apply weighted a (fun i w => c i + Real.log (Complex.normSq (v i w))) _ hm
  intro i
  exact (constant (c i)).with_unit (hv i) (hn i) (Eventually.of_forall fun _ => rfl)

theorem flat (h : LogFrame m z) (hm : ContDiff ℝ ∞ m) (ho : Ω z = Plane.dd m z)
    (hf : LogFrame f z) : FlatAt Ω f z := by
  obtain ⟨u,hu,hn,he⟩ := hf.unit
  refine ⟨fun _ => 0,0,u,contDiff_const,?_,EventuallyEq.rfl,hu,hn,?_⟩
  · rw [ho,Plane.harmonic hm h.harmonic]
    exact (Plane.harmonic contDiff_const (harmonicAt_const 0)).symm
  filter_upwards [he] with w hw
  rw [sub_zero,hw]

theorem retained_flat (h : LogFrame m z) (hm : ContDiff ℝ ∞ m)
    (ho : Ω z = Plane.dd m z) {v : ℂ → ℂ} (hv : AnalyticAt ℂ v z) (hn : v z ≠ 0)
    (hk : η =ᶠ[𝓝 (m z + Real.log (Complex.normSq (v z)))] id)
    (hf : ∀ᶠ w in 𝓝 z, f w = η (m w + Real.log (Complex.normSq (v w)))) :
    FlatAt Ω f z := by
  have hc : ContinuousAt (fun w => Complex.normSq (v w)) z :=
    Complex.continuous_normSq.continuousAt.comp hv.continuousAt
  have ht := hm.continuous.continuousAt.add (hc.log (Complex.normSq_pos.mpr hn).ne')
  apply h.flat hm ho
  apply h.with_unit hv hn
  filter_upwards [hf,ht.eventually hk] with w hw hw'
  exact hw.trans hw'

end LogFrame

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
