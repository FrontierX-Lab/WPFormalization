import Papers.WP.Proof.HigherOrder.V5ActualGaussianOrdinaryData

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The complete actual finite source and every ordinary Gaussian geometry
field are jointly produced. No ordinary Gaussian data or own analytic bound
is a premise of this theorem. The coefficient/remainder/overlap conclusions
of the final Gaussian theorem remain separate obligations. -/
lemma actual_source_and_gaussian_ordinary_data (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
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
      Nonempty (GaussianOrdinaryData p Ω U S Bc Yc νstar) := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert⟩ := one_joint_finite_model_with_tilt_domain P p hp
  have hfamily := hcert.1
  have hsource := hcert.2.1
  have hνstar : 0 < νstar := by
    rcases hcert with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hνstar,_⟩
    exact hνstar
  have hD := actual_gaussian_ordinary_data p νstar hνstar Ω U S Bc Yc hfamily.1 hfamily.2.1 hsource cU hcU hmap
  exact ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,cU,hcU,hmap,hcert,hD⟩

end WP.HigherOrder.V5
