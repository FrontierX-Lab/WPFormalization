import Papers.WP.Proof.HigherOrder.V5GaussianPreludeControls

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Joint actual source/Gaussian coefficient and cutoff prelude. The SAME
source tau satisfies the Gaussian endpoint geometry; the SAME H satisfies
the all-real-h native budget. Integral/remainder/overlap conclusions remain
separate later proofs, rather than assumptions of this producer. -/
lemma actual_joint_gaussian_prelude (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H cU : ℝ),
      0 < cU ∧
      (∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
          (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧
          x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical) ∧
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      ∃ D : GaussianOrdinaryData p Ω U S Bc Yc νstar, ∃ Ctilde Cn Bn CR DR cR : ℝ,
        GaussianActualCoefficientControl L D Bfe Ctilde Cn Bn ∧ GaussianGeometricControl D ∧
        GaussianCutoffControl D τ Cn ∧ PoissonRControl CR DR cR ∧
        ∀ h : ℝ, H ≤ h → Bfe*((⌊κ*h⌋₊:ℝ)+1)/h < 1/2 := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,D,Ctilde,Cn,Bn,hCoef,hGeo,hSmallτ⟩ :=
    one_joint_source_gaussian_small_cutoff P p hp
  obtain ⟨_hν,_hη,hτ,_ha0,_ha,_haa0,_hc,_hcPhase,_hC,_hH,hκ,_hκFE,hκB,_hcFE⟩ :=
    source_certificate_positive_scalars P p Ω U L S Bc Yc xν Qν Z Cfe Bfe cFE κ rsrc R ν0 νstar d η τ
      a0 a c cPhase Camp Cpo Bpo C H hcert
  have hBfe : 0 < Bfe := hcert.1.2.2.2.1
  obtain ⟨Hb,_hHb,hBudget⟩ := gaussian_real_native_budget Bfe κ hBfe hκ hκB
  let Hnew : ℝ := max H Hb
  have hcertNew := source_certificate_enlarge_threshold P p Ω U L S Bc Yc xν Qν Z Cfe Bfe cFE κ rsrc R
    ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H Hnew hcert (le_max_left _ _)
  let CnNew : ℝ := max Cn (2/D.radius)
  have hCoefNew := gaussian_coefficient_control_enlarge L D Bfe Ctilde Cn Bn CnNew Bn hCoef (le_max_left _ _) le_rfl
  have hCut := gaussian_cutoff_control_of_geometry p Ω U S Bc Yc νstar D hGeo τ CnNew hτ hSmallτ (le_max_right _ _)
  obtain ⟨CR,DR,cR,hRControl⟩ := actual_poisson_R_control
  refine ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,Hnew,cU,hcU,hmap,hcertNew,D,Ctilde,CnNew,Bn,CR,DR,cR,hCoefNew,hGeo,hCut,hRControl,?_⟩
  intro h hh
  exact hBudget h ((le_max_right _ _).trans hh)

end WP.HigherOrder.V5
