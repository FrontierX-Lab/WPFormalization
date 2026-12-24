import Papers.WP.Proof.Analysis.CuspHardy.WeakRadialRepresentative
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.WeakAngularPoincare

/-! The original weighted Hardy bound on almost every weak radial section. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CuspAngularNorm

open MeasureTheory Filter Set WP.V5.Spectral.CuspHardy WP.V5.Stage1.CuspFourier
open scoped ENNReal _root_.Topology

private theorem real_slice_L2_tendsto {μ : Measure ℝ} (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hf : MemLp f 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n-f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (u n x).re-(f x).re) 2 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  apply eLpNorm_mono_ae (((hu n).re.sub hf.re).aestronglyMeasurable)
  filter_upwards with x
  change ‖(u n x).re-(f x).re‖ ≤ ‖u n x-f x‖
  simpa only [Pi.sub_apply,Complex.sub_re,Real.norm_eq_abs] using Complex.abs_re_le_norm (u n x-f x)

/-- The functions and weak radial derivatives are taken on the same
physical band. There is an actual absolutely continuous representative and
its waist trace, and the original constants hold on almost every section. -/
theorem ae_weak_radial_finite_cusp_hardy (b R : ℝ) (hb : 0 < b) (hR : 0 < R)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (f d : ℝ × ℝ → ℂ) (seq dseq : ℕ → ℝ × ℝ → ℂ)
    (hf : MemLp f 2 ((volume.restrict (Ioc 0 R)).prod ν))
    (hd : MemLp d 2 ((volume.restrict (Ioc 0 R)).prod ν))
    (hs : ∀ n, MemLp (seq n) 2 ((volume.restrict (Ioc 0 R)).prod ν))
    (hds : ∀ n, MemLp (dseq n) 2 ((volume.restrict (Ioc 0 R)).prod ν))
    (hDeriv : ∀ᵐ θ ∂ν, ∀ n u, u ∈ Icc 0 R →
      HasDerivAt (fun t => seq n (t,θ)) (dseq n (u,θ)) u)
    (hConv : Tendsto (fun n => eLpNorm (seq n-f) 2 ((volume.restrict (Ioc 0 R)).prod ν))
      atTop (𝓝 0))
    (hdConv : Tendsto (fun n => eLpNorm (dseq n-d) 2 ((volume.restrict (Ioc 0 R)).prod ν))
      atTop (𝓝 0)) :
    ∀ᵐ θ ∂ν, ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 R ∧
      F =ᵐ[volume.restrict (Ioc 0 R)] (fun u => (f (u,θ)).re) ∧
      deriv F =ᵐ[volume.restrict (Ioc 0 R)] (fun u => (d (u,θ)).re) ∧
      (∫ u in (0 : ℝ)..R, b^2*(f (u,θ)).re^2/(1+b*u)^2) ≤
        2*b*(F 0)^2 + 8*(∫ u in (0 : ℝ)..R, (d (u,θ)).re^2) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  obtain ⟨ns,hns,hfLimit⟩ := exists_ae_L2_slice_subsequence μ ν seq f hs hf hConv
  obtain ⟨ms,hms,hdLimit⟩ := exists_ae_L2_slice_subsequence μ ν (dseq ∘ ns) d
    (fun n => hds (ns n)) hd (hdConv.comp hns.tendsto_atTop)
  have hsAll := ae_all_iff.mpr fun n => ae_slice_memLp (hs (ns (ms n)))
  have hdsAll := ae_all_iff.mpr fun n => ae_slice_memLp (hds (ns (ms n)))
  filter_upwards [hDeriv,hfLimit,hdLimit,ae_slice_memLp hf,ae_slice_memLp hd,hsAll,hdsAll]
    with θ hC hfθ hdθ hfMem hdMem hsMem hdsMem
  let fθ := fun u : ℝ => (f (u,θ)).re
  let dθ := fun u : ℝ => (d (u,θ)).re
  let a := fun n u => seq (ns (ms n)) (u,θ)
  let a' := fun n u => dseq (ns (ms n)) (u,θ)
  obtain ⟨F,hF,hRep,hWeak⟩ := radial_representative_of_strong_L2_limit R hR fθ dθ
    (fun n t => (a n t).re) (fun n t => (a' n t).re) hdMem.re (fun n => (hdsMem n).re)
    (fun n u hu => Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hC (ns (ms n)) u hu))
    (real_slice_L2_tendsto a (fun u => f (u,θ)) hsMem hfMem (hfθ.comp hms.tendsto_atTop))
    (real_slice_L2_tendsto a' (fun u => d (u,θ)) hdsMem hdMem hdθ)
  have hInt : IntervalIntegrable (fun u => (dθ u)^2) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    have hdReal : MemLp dθ 2 μ := hdMem.re
    have hh := (memLp_two_iff_integrable_sq_norm hdReal.aestronglyMeasurable).mp hdReal
    change Integrable (fun u => (dθ u)^2) μ
    simpa only [Real.norm_eq_abs,sq_abs] using hh
  have hConv : (fun u => (deriv F u)^2) =ᵐ[μ] (fun u => (dθ u)^2) :=
    hWeak.mono fun _ hu => congrArg (fun z : ℝ => z^2) hu
  have hE : IntervalIntegrable (fun u => (deriv F u)^2) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact hInt.1.congr hConv.symm
  have hMass : massDensity b F =ᵐ[μ] massDensity b fθ :=
    hRep.mono fun u hu => by simp only [massDensity,hu]
  have h := (finite_cusp_hardy_sharp_of_absolutelyContinuous b R hb hR.le F hF hE).2
  simp only [intervalIntegral.integral_of_le hR.le] at h ⊢
  rw [integral_congr_ae hMass,integral_congr_ae hConv] at h
  have hn : 0 ≤ ∫ u in Ioc (0 : ℝ) R, (dθ u)^2 := integral_nonneg fun _ => sq_nonneg _
  exact ⟨F,hF,hRep,hWeak,by
    change (∫ u in Ioc (0 : ℝ) R, massDensity b fθ u) ≤ _
    linarith⟩

end WP.V5.Spectral.CuspAngularNorm
