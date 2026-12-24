import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreNodalWeight

/-! Vertical flatness for weighted averages of logarithmic norms in local holomorphic frames. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral.Relative

def LogFrame (m : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ ∀ᶠ w in 𝓝 z, m w = 2 * (u w).re

namespace LogFrame

variable {m n : ℂ → ℝ} {z : ℂ}

theorem congr (h : LogFrame m z) (he : n =ᶠ[𝓝 z] m) : LogFrame n z := by
  obtain ⟨u,hu,hg⟩ := h
  exact ⟨u,hu,he.trans hg⟩

theorem constant (c : ℝ) : LogFrame (fun _ => c) z := by
  refine ⟨fun _ => ((c / 2 : ℝ) : ℂ),analyticAt_const,Eventually.of_forall fun _ => ?_⟩
  simp only [Complex.ofReal_re]
  ring

theorem add (h : LogFrame m z) (k : LogFrame n z) : LogFrame (m + n) z := by
  obtain ⟨u,hu,hg⟩ := h
  obtain ⟨v,hv,hh⟩ := k
  refine ⟨fun w => u w + v w,hu.add hv,?_⟩
  filter_upwards [hg,hh] with w hw ht
  rw [Pi.add_apply,hw,ht,Complex.add_re,mul_add]

theorem of_unit {v : ℂ → ℂ} (hv : AnalyticAt ℂ v z) (hn : v z ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, m w = Real.log (Complex.normSq (v w))) : LogFrame m z := by
  let c := Real.log ‖v z‖
  have ha : AnalyticAt ℂ (fun w => Complex.log (v w / v z)) z :=
    hv.div_const.clog (by rw [div_self hn]; exact Complex.one_mem_slitPlane)
  refine ⟨fun w => Complex.log (v w / v z) + (c : ℂ),ha.add analyticAt_const,?_⟩
  filter_upwards [h,hv.continuousAt.eventually_ne hn] with w hw ht
  rw [hw,Complex.normSq_eq_norm_sq,Real.log_pow,Complex.add_re,Complex.log_re,
    norm_div,Real.log_div (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hn),
    Complex.ofReal_re]
  simp [c]

theorem weighted {ι : Type} [Fintype ι] (a : ι → ℝ) (f : ι → ℂ → ℝ)
    (hf : ∀ i, LogFrame (f i) z)
    (h : ∀ᶠ w in 𝓝 z, m w = ∑ i, a i * f i w) : LogFrame m z := by
  choose u hu he using hf
  let g (i : ι) (w : ℂ) := (a i : ℂ) * u i w
  refine ⟨fun w => ∑ i, g i w,Finset.analyticAt_fun_sum _ (fun i _ =>
    analyticAt_const.mul (hu i)),?_⟩
  filter_upwards [h,eventually_all.mpr he] with w hw hh
  rw [hw,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hh i]
  simp only [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem unit (h : LogFrame m z) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v z ∧ v z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, m w = Real.log (Complex.normSq (v w)) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨Complex.exp ∘ u,hu.cexp,Complex.exp_ne_zero _,?_⟩
  filter_upwards [he] with w hw
  simp [hw,Complex.normSq_eq_norm_sq,Complex.norm_exp,Real.log_pow]

theorem harmonic (h : LogFrame m z) : HarmonicAt m z := by
  obtain ⟨_,hu,hn,he⟩ := h.unit
  exact log_unit hu hn he

end LogFrame

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
