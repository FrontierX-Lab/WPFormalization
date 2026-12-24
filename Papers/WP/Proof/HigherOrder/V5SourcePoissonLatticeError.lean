import Papers.WP.Proof.HigherOrder.V5ActualSwitchingLattice

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma source_linear_poisson_cutoff (κ cp h : ℝ) (K : ℕ)
    (hcp : 0 < cp) (hκ : cp < κ/2) (hsmall : 2*cp < 1)
    (hh : 0 < h) (hH : 1/cp ≤ h) (hK : (K:ℝ) ≤ cp*h) :
    K < ⌊κ*h⌋₊ ∧ (K:ℝ) ≤ h/2 := by
  have hκp : 0 < κ := by linarith
  have h1 : 1 ≤ cp*h := by
    have ht := (div_le_iff₀ hcp).mp hH
    nlinarith only [ht]
  refine ⟨?_,by nlinarith only [hK,mul_lt_mul_of_pos_right hsmall hh]⟩
  apply Nat.lt_of_lt_of_le (Nat.lt_succ_self K)
  apply (Nat.le_floor_iff (mul_nonneg hκp.le hh.le)).mpr
  push_cast
  have ht := mul_lt_mul_of_pos_right hκ hh
  linarith

/-- The literal same-J Poisson expansion on the actual genus/cusp lattice.
The certificate is consumed internally; the final joint producer supplies it. -/
lemma source_poisson_lattice_error (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H cp : ℝ)
    (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hcp : 0 < cp) (hcpκ : cp < κ/2) (hcpsmall : 2*cp < 1)
    (g k : ℕ) (hs : Stable g p) (hg : H ≤ (complexity g p:ℝ))
    (hHcp : 1/cp ≤ (complexity g p:ℝ)) (hν : (k:ℝ)/(complexity g p:ℝ) ≤ νstar) :
    WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k:ℂ)=
      poissonFamilyOperator (fun s=>originPoissonAmplitude P p s Bc L Z)
        ⌊κ*(complexity g p:ℝ)⌋₊ (complexity g p:ℝ) k/
          poissonLeadingAmplitude P p Bc L Z ((k:ℝ)/(complexity g p:ℝ)) ∧
    ∀ K : ℕ,(K:ℝ) ≤ cp*(complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let Y := densityY (2*(k:ℝ)/h)
      ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
        ∑ n ∈ Finset.range (K+1),originExtractedCoefficientFamily P p S Bc L Z n Y/(h:ℂ)^n‖ ≤
        Cpo*Bpo^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+C*Real.exp (-a*h) := by
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  let h : ℝ := complexity g p
  let ν : ℝ := (k:ℝ)/h
  let Y : ℝ := densityY (2*(k:ℝ)/h)
  have hh : 0 < h := zero_lt_one.trans (h39.trans_le hg)
  have hν0 : ν ≤ ν0 := hν.trans h15.le
  have hexact := source_poisson_exact_normalization P p Ω U L S Bc Yc xν Qν Z
    Cfe Bfe R rsrc ν0 κ h01 h02 h08 h13 h24 h25 g k hh hν0
  refine ⟨hexact,?_⟩
  rcases hG g hs hg with ⟨q01,q02,q03,q04,q05,q06,q07,q08,q09,q10,q11,q12,q13⟩
  intro K hK
  dsimp only
  have hCut := source_linear_poisson_cutoff κ cp h K hcp hcpκ hcpsmall hh hHcp hK
  have hP := q05 k K hν0 hCut.1 hCut.2
  have hQ := WP.Analysis.V5.actual_extractionQ_positive g p k hh
  have hdiff : ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
      WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k:ℂ)‖ ≤
      C*Real.exp (-a*h) := by
    rw [←sub_div,norm_div,Complex.norm_of_nonneg hQ.le]
    apply (div_le_iff₀ hQ).mpr
    exact (q13 k hν).trans_eq (by ring)
  have hY := densityY_spec (2*(k:ℝ)/h) (by positivity)
  have hμ : originPoissonParameter S (Y:ℂ)=(ν:ℂ) := by
    rw [source_origin_parameter_full_physical p Ω U S Bc Yc h02 Y hY.1]
    rw [hY.2]
    dsimp only [ν]
    push_cast
    ring
  have hsum : (∑ n ∈ Finset.range (K+1),originExtractedCoefficientFamily P p S Bc L Z n Y/(h:ℂ)^n)=
      ∑ n ∈ Finset.range (K+1),(h:ℂ)⁻¹^n*
        normalizedPoissonFamilyCoefficient (fun s=>originPoissonAmplitude P p s Bc L Z) n (ν:ℂ) := by
    apply Finset.sum_congr rfl
    intro n _hn
    unfold originExtractedCoefficientFamily
    rw [hμ]
    simp only [inv_pow]
    ring
  calc
    _ ≤ ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
          WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k:ℂ)‖+
        ‖WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k/(extractionQ g p k:ℂ)-
          ∑ n ∈ Finset.range (K+1),originExtractedCoefficientFamily P p S Bc L Z n Y/(h:ℂ)^n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C*Real.exp (-a*h)+Cpo*Bpo^(K+1)*((K+1).factorial:ℝ)/h^(K+1) :=
      add_le_add hdiff (by rw [hexact,hsum];simpa only [h,ν,Complex.ofReal_div,Complex.ofReal_natCast] using hP)
    _ = _ := by ring

end WP.HigherOrder.V5
