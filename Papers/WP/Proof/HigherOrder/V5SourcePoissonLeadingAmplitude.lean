import Papers.WP.Proof.HigherOrder.V5SourcePoissonLeadingDiagonal
import Papers.WP.Proof.HigherOrder.OriginPoissonNormalization

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma source_origin_marked_amplitude_physical (P : PsiTheory) (p : ℕ)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (s : ℕ) (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    originMarkedAmplitude P p s Bc L (x:ℂ)=
      ((extractionB p x*markedCoefficient P p s (inverseY x):ℝ):ℂ) := by
  have hy := (inverseY_branch x hx).1
  unfold originMarkedAmplitude
  rw [PositiveConvolution.planarInverse_ofReal P x hx,
    (hsource.2.2.2.2.2.2.2.2.2.2.2.2 x hx).2.1,hfamily.2.2.2.2.2.2.1 s _ ⟨hy.1,hy.2.le⟩]
  exact (Complex.ofReal_mul _ _).symm

lemma source_poisson_leading_amplitude_full (P : PsiTheory) (p : ℕ)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe R rsrc ν0 : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hOrd : OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc) (hν0R : ν0 < R)
    (hTrace : ∀ ν ∈ Icc (0:ℝ) ν0,xν (ν:ℂ)=(XR (densityY (2*ν)):ℂ)) :
    ∀ ν ∈ Ioc (0:ℝ) ν0,
      poissonFamilyCoefficient (fun j => originPoissonAmplitude P p j Bc L Z) 0 (ν:ℂ)=
        ((extractionB p (XR (densityY (2*ν)))*Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))):ℝ):ℂ) := by
  have hUnit := source_poisson_phase_leading_diagonal p Ω U S Bc Yc xν Qν Z R rsrc ν0 hsource hOrd hν0R hTrace
  rcases hOrd with ⟨_hR,_hrs,_hrxc,_hSb,_hBcb,_hxa,_hQa,_hZa,_hqA,_hS0,_hSd,_hBc0,_hx0,_hxd,_hQ0,_hTr,haxes,_hphase⟩
  intro ν hν
  let x : ℝ := XR (densityY (2*ν))
  have hx : x ∈ Ioo (0:ℝ) xCritical := (physicalDensitySaddle_spec ν hν.1).1
  have hn : ‖(ν:ℂ)‖ < R := by rw [Complex.norm_of_nonneg hν.1.le]; exact hν.2.trans_lt hν0R
  have hZdiag : Z ((ν:ℂ),(ν:ℂ))=(x:ℂ) := (haxes _ hn).2.2.2.2.trans (hTrace ν ⟨hν.1.le,hν.2⟩)
  rw [poissonFamilyCoefficient_zero,originPoissonAmplitude,phaseAmplitude_eq_mul_unit,hZdiag,
    source_origin_marked_amplitude_physical P p Ω U L S Bc Yc Cfe Bfe hfamily hsource 0 x ⟨hx.1.le,hx.2⟩,
    hUnit ν hν]
  simp only [markedCoefficient_zero,mul_one,Complex.ofReal_mul,x]

end WP.HigherOrder.V5
