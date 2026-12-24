import Papers.WP.Proof.HigherOrder.V5SameSourceFinalLatticeBound
import Papers.WP.Proof.HigherOrder.V5OverlapConclusionsDefinitions
import Papers.WP.Proof.Analysis.GevreyOneOptimalTruncation

set_option maxHeartbeats 4200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Every original overlap clause for the same already produced source and
Gaussian family, including the actual lattice induction and common optimal
threshold. No replacement finite model or growing-order premise is used. -/
lemma same_source_overlap_conclusions (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hgauss : GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR)
    (hcpκ : cp < κ/2) (hcpsmall : 2*cp < 1)
    (hentropy : 2*cp*Real.log (Real.exp 1/(2*cp)) < a) :
    ∃ (ΩP ΩA : Set ℂ) (A : ℕ → ℂ → ℂ) (Cf Bf cprime Hfinal Cexp aexp : ℝ),
      OverlapConclusions P p Ω U L S Bc Yc Z ν0 νstar κ a H D ΩP ΩA A
        Cf Bf cp cprime Hfinal Cexp aexp := by
  have hcert0 := hcert
  have hgauss0 := hgauss
  obtain ⟨ΩP,ΩA,A,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ :=
    same_source_analytic_overlap P p hp Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H D Ctilde Cn Bn cp CR DR cR
      hcert hgauss hcpκ hcpsmall
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  rcases hgauss with ⟨g01,g02,g03,g04,g05,g06,g07,g08,g09,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25⟩
  let Cf : ℝ := Cpo+C+2*Cn
  let Bf : ℝ := 1+Bpo+Bn
  have hCn : 0 ≤ Cn := zero_le_one.trans g02
  have hBn : 0 ≤ Bn := zero_le_one.trans g03
  have hC : 0 ≤ C := zero_le_one.trans h38
  have hCf : 0 < Cf := by dsimp only [Cf];positivity
  have hBf : 1 ≤ Bf := by dsimp only [Bf];linarith
  have hBfp : 0 < Bf := zero_lt_one.trans_le hBf
  let cap : ℝ := min (cp/2) (1/(2*Bf))
  have hcap : 0 < cap := lt_min (half_pos g04) (by positivity)
  obtain ⟨cprime,aexp,Hopt,hcprime,hprimecap,haexp,hHopt,hopt⟩ :=
    WP.Analysis.V5.gevreyOne_optimal_scalar Bf cap hBfp hcap
  have hprimecp : cprime < cp := hprimecap.trans_lt ((min_le_left _ _).trans_lt (half_lt_self g04))
  have hBprime : Bf*cprime < 1 := by
    have ht := (le_div_iff₀ (show 0 < 2*Bf by positivity)).mp (hprimecap.trans (min_le_right _ _))
    nlinarith only [ht]
  let Hfinal : ℝ := max H (max (1/cp) Hopt)
  have hHH : H ≤ Hfinal := le_max_left _ _
  have hHcp : 1/cp ≤ Hfinal := (le_max_left _ _).trans (le_max_right _ _)
  have hHoptFinal : Hopt ≤ Hfinal := (le_max_right _ _).trans (le_max_right _ _)
  have hFinal := same_source_final_lattice_bound P p Ω U ΩP L S Bc Yc xν Qν Z
    Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H D Ctilde Cn Bn cp CR DR cR Hfinal A
    hcert0 hgauss0 hcpκ hcpsmall hentropy hHH hHcp p04 p11 p12
  refine ⟨ΩP,ΩA,A,Cf,Bf,cprime,Hfinal,Cf,aexp,?_⟩
  refine ⟨p01,p02,p03,p04,p05,p06,p07,p08,hCf,hBf,hcprime,hprimecp,hBprime,hHH,hHcp,hCf,haexp,
    p09,?_,p11,p12,p13,p14,p15,p16,?_,p18,?_,?_,?_,?_,?_,hFinal,?_⟩
  · intro n z hz
    exact (p10 n z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show Cpo+Cn ≤ Cf from by dsimp only [Cf];linarith)
        (pow_nonneg hBfp.le n)) (Nat.cast_nonneg _))
  · intro n Y hY
    exact p17 n Y ⟨hY.1.le,hY.2.le⟩
  · intro Y hY
    exact actual_switching_lattice p νstar Hfinal Y h14 hY
  · intro j hLower
    exact same_source_switching_estimate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H D Ctilde Cn Bn cp CR DR cR
      hcert0 hgauss0 hcpκ hcpsmall j hLower
  · intro g k hs hg
    dsimp only
    intro hν
    have hgH := hHH.trans hg
    have hh : 0 < (complexity g p:ℝ) := zero_lt_one.trans (h39.trans_le hgH)
    have hP := source_poisson_lattice_error P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H cp
      hcert0 g04 hcpκ hcpsmall g k hs hgH (hHcp.trans hg) hν
    refine ⟨hP.1,?_⟩
    intro K hK
    exact (hP.2 K hK).trans (add_le_add
      (gaussian_factorial_majorant_mono Cpo Bpo Cf Bf (complexity g p:ℝ) (K+1)
        h21.le hCf.le (by dsimp only [Cf];linarith) (by dsimp only [Bf];linarith) hh)
      (mul_le_mul_of_nonneg_right (show C ≤ Cf from by dsimp only [Cf];linarith) (Real.exp_nonneg _)))
  · intro g k hs hg
    dsimp only
    intro hratio K hK
    have hgH := hHH.trans hg
    have hh : 0 < (complexity g p:ℝ) := zero_lt_one.trans (h39.trans_le hgH)
    have hk : 1 ≤ k := by
      by_contra hn
      have hk0 : k=0 := by omega
      subst k
      simp only [Nat.cast_zero,zero_div] at hratio
      linarith only [h14,hratio]
    have hGa := (g25 g k hs hgH hk hratio).2.2 K hK
    exact hGa.trans (add_le_add
      (gaussian_factorial_majorant_mono Cn Bn Cf Bf (complexity g p:ℝ) (K+1)
        hBn hCf.le (by dsimp only [Cf];linarith) (by dsimp only [Bf];linarith) hh)
      (mul_le_mul_of_nonneg_right (show Cn ≤ Cf from by dsimp only [Cf];linarith) (Real.exp_nonneg _)))
  · intro h hh N hN hNcap
    exact switching_residual_absorption cp a Bf g04 hcpsmall hentropy hBf h hh N hN hNcap
  · intro g k hs hg
    have hgH := hHH.trans hg
    have hh : 0 < (complexity g p:ℝ) := zero_lt_one.trans (h39.trans_le hgH)
    have hK : (⌊cprime*(complexity g p:ℝ)⌋₊:ℝ) ≤ cp*(complexity g p:ℝ) :=
      (Nat.floor_le (mul_nonneg hcprime.le hh.le)).trans
        (mul_le_mul_of_nonneg_right hprimecp.le hh.le)
    exact (hFinal g k _ hs hg hK).trans (by
      convert mul_le_mul_of_nonneg_left (hopt (complexity g p:ℝ) (hHoptFinal.trans hg)) hCf.le using 1
      ring)

end WP.HigherOrder.V5
