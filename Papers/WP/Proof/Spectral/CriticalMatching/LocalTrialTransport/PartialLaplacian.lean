import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.LocalTrialTransport
open Set MeasureTheory

/-- Spatial differentiation of a jointly smooth family remains jointly smooth.
No norm bound or residual conclusion is among the assumptions. -/
theorem spatial_fderiv_smooth {F : ℝ × ℂ → ℂ} {Ω : Set (ℝ × ℂ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => fderiv ℝ (fun z => F (p.1,z)) p.2) Ω := by
  intro p hp
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℂ) × ℂ => F (q.1.1,q.2))
      (p,p.2) :=
    (hF.contDiffAt (hΩ.mem_nhds hp)).comp _ (by fun_prop)
  exact (hf.fderiv (by fun_prop) (by simp)).contDiffWithinAt

theorem spatial_second_fderiv_smooth {F : ℝ × ℂ → ℂ} {Ω : Set (ℝ × ℂ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => fderiv ℝ (fun z => fderiv ℝ (fun w => F (p.1,w)) z) p.2) Ω := by
  let G : ℝ × ℂ → (ℂ →L[ℝ] ℂ) := fun p => fderiv ℝ (fun w => F (p.1,w)) p.2
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G Ω := spatial_fderiv_smooth hΩ hF
  intro p hp
  have hf : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℂ) × ℂ => fderiv ℝ (fun w => F (q.1.1,w)) q.2) (p,p.2) :=
    by
      change ContDiffAt ℝ (⊤ : ℕ∞) (G ∘ (fun q : (ℝ × ℂ) × ℂ => (q.1.1,q.2))) (p,p.2)
      exact (hG.contDiffAt (hΩ.mem_nhds hp)).comp _
        (show ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℂ) × ℂ => (q.1.1,q.2)) (p,p.2) by fun_prop)
  exact (hf.fderiv (by fun_prop) (by simp)).contDiffWithinAt

/-- The genuine Euclidean spatial Laplacian, rather than an independent error
field, varies continuously on every normal smooth local family chart. -/
theorem spatial_laplacian_continuous {F : ℝ × ℂ → ℂ} {Ω : Set (ℝ × ℂ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω) :
    ContinuousOn (fun p : ℝ × ℂ => Laplacian.laplacian (fun z => F (p.1,z)) p.2) Ω := by
  have hG := (spatial_second_fderiv_smooth hΩ hF).continuousOn
  have h1 := (hG.clm_apply (continuousOn_const (c := (1:ℂ)))).clm_apply
    (continuousOn_const (c := (1:ℂ)))
  have hI := (hG.clm_apply (continuousOn_const (c := Complex.I))).clm_apply
    (continuousOn_const (c := Complex.I))
  convert h1.add hI using 1
  funext p
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply]

/-- The literal positive hyperbolic differential expression is continuous;
the factor is the actual physical height squared. -/
theorem hyperbolic_expression_continuous {F : ℝ × ℂ → ℂ} {Ω : Set (ℝ × ℂ)}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω) :
    ContinuousOn (fun p : ℝ × ℂ => -((p.2.im^2 : ℝ):ℂ) *
      Laplacian.laplacian (fun z => F (p.1,z)) p.2) Ω := by
  apply ContinuousOn.mul _ (spatial_laplacian_continuous hΩ hF)
  exact (by fun_prop : Continuous (fun p : ℝ × ℂ => -((p.2.im^2 : ℝ):ℂ))).continuousOn

theorem hyperbolic_residual_continuous {F : ℝ × ℂ → ℂ} {Ω : Set (ℝ × ℂ)}
    {β : ℝ → ℝ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F Ω)
    (hβ : ContinuousOn (fun p : ℝ × ℂ => β p.1) Ω) :
    ContinuousOn (fun p : ℝ × ℂ => -((p.2.im^2 : ℝ):ℂ) *
      Laplacian.laplacian (fun z => F (p.1,z)) p.2 - (β p.1:ℂ)*F p) Ω :=
  (hyperbolic_expression_continuous hΩ hF).sub
    ((Complex.continuous_ofReal.comp_continuousOn hβ).mul hF.continuousOn)

end WP.V5.Stage1.LocalTrialTransport
