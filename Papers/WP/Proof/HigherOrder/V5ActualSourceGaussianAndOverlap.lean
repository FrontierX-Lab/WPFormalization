import Papers.WP.Proof.HigherOrder.V5SameSourceOverlapConclusions

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory Asymptotics
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology BigOperators

/-- The complete original joint Gaussian/Poisson switching target, on a single
actual finite marked source model. Every source, G1 and overlap assertion is
produced internally from P,p,hp. -/
theorem actual_source_gaussian_and_overlap (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
    ∃ (D : GaussianOrdinaryData p Ω U S Bc Yc νstar)
      (Ctilde Cn Bn cp CR DR cR : ℝ) (ΩP ΩA : Set ℂ) (A : ℕ → ℂ → ℂ)
      (Cf Bf cprime Hfinal Cexp aexp : ℝ),
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      0 < cp ∧ cp < κ/2 ∧ cp ≤ cR*νstar/2 ∧ 2*cp < 1 ∧
      2*cp*Real.log (Real.exp 1/(2*cp)) < a ∧
      GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR ∧
      OverlapConclusions P p Ω U L S Bc Yc Z ν0 νstar κ a H D ΩP ΩA A
        Cf Bf cp cprime Hfinal Cexp aexp := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,D,Ctilde,Cn,Bn,cp,CR,DR,cR,hcert,hcp,hcpκ,hcpr,hcpsmall,hentropy,hgauss⟩ :=
    actual_source_gaussian_conclusions P p hp
  obtain ⟨ΩP,ΩA,A,Cf,Bf,cprime,Hfinal,Cexp,aexp,hOverlap⟩ := same_source_overlap_conclusions
    P p hp Ω U L S Bc Yc xν Qν Z Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase
      Camp Cpo Bpo C H D Ctilde Cn Bn cp CR DR cR hcert hgauss hcpκ hcpsmall hentropy
  exact ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,H,D,Ctilde,Cn,Bn,cp,CR,DR,cR,ΩP,ΩA,A,Cf,Bf,cprime,Hfinal,Cexp,aexp,
    hcert,hcp,hcpκ,hcpr,hcpsmall,hentropy,hgauss,hOverlap⟩

end WP.HigherOrder.V5
