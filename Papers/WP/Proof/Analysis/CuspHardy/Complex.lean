import Papers.WP.Proof.Analysis.CuspHardy.HalfLine

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspHardy
open Set MeasureTheory Filter
open scoped _root_.Topology

lemma complex_norm_sq_split (z:ℂ) : ‖z‖^2=z.re^2+z.im^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- The half-line cusp bound for the complex-valued smooth representatives
used in the literal actual eigenspace. Both real components are integrated;
no real-valued eigenfunction convention or half-area normalization is used. -/
theorem complex_halfline_cusp_hardy (b:ℝ)(hb:0 < b)(f fp:ℝ→ℂ)
    (hf:∀u:ℝ,0 ≤ u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (0:ℝ)))
    (hEnergy:IntegrableOn (fun u:ℝ=>‖fp u‖^2) (Ioi (0:ℝ))) :
    IntegrableOn (fun u:ℝ=>b^2*‖f u‖^2/(1+b*u)^2) (Ioi (0:ℝ)) ∧
    (∫u in Ioi (0:ℝ),b^2*‖f u‖^2/(1+b*u)^2) ≤
      2*b*‖f 0‖^2+8*(∫u in Ioi (0:ℝ),‖fp u‖^2) := by
  have hfre:∀u:ℝ,0 ≤ u→HasDerivAt (fun x=>(f x).re) (fp u).re u:=by
    intro u hu
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hf u hu)
  have hfim:∀u:ℝ,0 ≤ u→HasDerivAt (fun x=>(f x).im) (fp u).im u:=by
    intro u hu
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hf u hu)
  have hcre:ContinuousOn (fun u=>(fp u).re) (Ici (0:ℝ)):=
    Complex.continuous_re.comp_continuousOn hfp
  have hcim:ContinuousOn (fun u=>(fp u).im) (Ici (0:ℝ)):=
    Complex.continuous_im.comp_continuousOn hfp
  have hire:IntegrableOn (fun u:ℝ=>(fp u).re^2) (Ioi (0:ℝ)):=by
    have ha:AEStronglyMeasurable (fun u:ℝ=>(fp u).re^2) (volume.restrict (Ioi (0:ℝ))):=by
      have hc:ContinuousOn (fun u:ℝ=>(fp u).re^2) (Ioi (0:ℝ)):=by
        intro u hu
        exact ((hcre.mono Ioi_subset_Ici_self) u hu).pow 2
      exact hc.aestronglyMeasurable (μ:=volume) measurableSet_Ioi
    apply hEnergy.mono' ha
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),complex_norm_sq_split]
    nlinarith [sq_nonneg (fp u).im]
  have hiim:IntegrableOn (fun u:ℝ=>(fp u).im^2) (Ioi (0:ℝ)):=by
    have ha:AEStronglyMeasurable (fun u:ℝ=>(fp u).im^2) (volume.restrict (Ioi (0:ℝ))):=by
      have hc:ContinuousOn (fun u:ℝ=>(fp u).im^2) (Ioi (0:ℝ)):=by
        intro u hu
        exact ((hcim.mono Ioi_subset_Ici_self) u hu).pow 2
      exact hc.aestronglyMeasurable (μ:=volume) measurableSet_Ioi
    apply hEnergy.mono' ha
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),complex_norm_sq_split]
    nlinarith [sq_nonneg (fp u).re]
  obtain ⟨hmre,here⟩:=halfline_cusp_hardy_sharp b hb (fun u=>(f u).re) (fun u=>(fp u).re) hfre hcre hire
  obtain ⟨hmim,heim⟩:=halfline_cusp_hardy_sharp b hb (fun u=>(f u).im) (fun u=>(fp u).im) hfim hcim hiim
  have hm: (fun u:ℝ=>b^2*‖f u‖^2/(1+b*u)^2)=
      (fun u=>massDensity b (fun x=>(f x).re) u+massDensity b (fun x=>(f x).im) u):=by
    funext u
    rw [complex_norm_sq_split]
    unfold massDensity
    ring
  have hEsplit:(∫u in Ioi (0:ℝ),‖fp u‖^2)=
      (∫u in Ioi (0:ℝ),(fp u).re^2)+(∫u in Ioi (0:ℝ),(fp u).im^2):=by
    simp_rw [complex_norm_sq_split]
    exact integral_add hire hiim
  constructor
  · rw [hm]
    exact hmre.add hmim
  · rw [hm,integral_add hmre hmim,hEsplit,complex_norm_sq_split]
    have hposre:0 ≤ ∫u in Ioi (0:ℝ),(fp u).re^2:=integral_nonneg (fun _=>sq_nonneg _)
    have hposim:0 ≤ ∫u in Ioi (0:ℝ),(fp u).im^2:=integral_nonneg (fun _=>sq_nonneg _)
    linarith

end WP.V5.Spectral.CuspHardy
