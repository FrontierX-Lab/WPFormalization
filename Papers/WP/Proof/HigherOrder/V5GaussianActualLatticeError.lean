import Papers.WP.Proof.HigherOrder.V5GaussianCriticalCoefficientIdentification
import Papers.WP.Proof.HigherOrder.V5GaussianLatticeCentralIntegral

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_actual_lattice_segment (g p k : ℕ) (ν : ℝ) (hν : 0 < ν)
    (hh : 0 < (complexity g p:ℝ)) (hratio : ν/2 ≤ (k:ℝ)/(complexity g p:ℝ)) :
    densityY (2*(k:ℝ)/(complexity g p:ℝ)) ∈ Ico (densityY ν) y₀ := by
  have hnum : 0 ≤ 2*(k:ℝ)/(complexity g p:ℝ) := by positivity
  have hY := densityY_spec _ hnum
  refine ⟨?_,hY.1.2⟩
  have hN := densityY_spec ν hν.le
  by_contra hn
  have hd := density_strictMonoOn hY.1 hN.1 (lt_of_not_ge hn)
  rw [hY.2,hN.2] at hd
  rw [show 2*(k:ℝ)/(complexity g p:ℝ)=2*((k:ℝ)/(complexity g p:ℝ)) by ring] at hd
  linarith only [hd,hratio]

/-- The already proved actual all-cusp G1 theorem, together with the newly
proved SAME-source coefficient identification, supplies the actual lattice
error with no model-error premise. The old G2 theorem is not used. -/
lemma gaussian_actual_lattice_error (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < ν)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D) :
    ∃ C B cp H : ℝ, 0 < C ∧ 0 < B ∧ 0 < cp ∧ 1 < H ∧
      ∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
      ν/2 ≤ (k:ℝ)/(complexity g p:ℝ) → ∀ K : ℕ, (K:ℝ) ≤ cp*(complexity g p:ℝ) →
      let h : ℝ := complexity g p
      let Y := densityY (2*(k:ℝ)/h)
      ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
        ∑ n ∈ Finset.range (K+1),gaussianExtractedCandidate L D n Y/(h:ℂ)^n‖ ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  obtain ⟨C,B,cp,H,hC,hB,hcp,_hH,_hExt,_hZero,hError,_hOpt⟩ := actual_canonical_expansion P p hp
  refine ⟨C,B,cp,max H 2,hC,hB,hcp,lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_right _ _),?_⟩
  intro g k hs hg hratio K hK
  let h : ℝ := complexity g p
  let Y : ℝ := densityY (2*(k:ℝ)/h)
  have hgH : H ≤ h := (le_max_left _ _).trans hg
  have hh : 0 < h := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ((le_max_right _ _).trans hg)
  have hY := gaussian_actual_lattice_segment g p k ν hν hh hratio
  have hYpos : 0 < Y := (gaussian_positive_density_parameter ν hν).trans_le hY.1
  have hYhigh : Y < y₀ := hY.2
  have hCoef : WP.coeff (sourceMarkedFunction P g p) k=(realCoeff (iteratedDeriv p (Phi P g)) k:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im,sourceMarkedFunction] using (marked_generating_nonnegative_coefficients P g p hp hs k).2
  have hsum : (∑ n ∈ Finset.range (K+1),gaussianExtractedCandidate L D n Y/(h:ℂ)^n)=
      ((∑ n ∈ Finset.range (K+1),extractedCoefficient P p n Y/h^n:ℝ):ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n _hn
    rw [gaussian_actual_extracted_physical P p hp Ω U L S Bc Yc Cfe Bfe ν hfamily hsource hν D hgeo Y hY n]
    simp only [extractedCoefficient,ite_eq_right hYpos.ne',ite_eq_right hYhigh.ne]
  change ‖WP.coeff (sourceMarkedFunction P g p) k/(extractionQ g p k:ℂ)-
    ∑ n ∈ Finset.range (K+1),gaussianExtractedCandidate L D n Y/(h:ℂ)^n‖ ≤ _
  rw [hCoef,hsum,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hError g k K hgH hK

end WP.HigherOrder.V5
