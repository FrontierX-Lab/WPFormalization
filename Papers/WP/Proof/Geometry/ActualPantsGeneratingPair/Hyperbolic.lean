import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Words
import Papers.WP.Proof.Geometry.HyperbolicClassification

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

lemma parabolicA_natpow (w : ℝ) (n : ℕ) : parabolicA w^n=parabolicA ((n:ℝ)*w) := by
  simpa only [zpow_natCast,Int.cast_natCast] using parabolicA_zpow w (n:ℤ)

/-- Literal trace of the actual candidate; all signs are retained. -/
lemma generating_word_trace (w : ℝ) (n : ℕ) :
    Matrix.trace (generatingWord w n).val=2-(n:ℝ)*w^2 := by
  rw [generatingWord,parabolicA_natpow]
  change Matrix.trace ((!![1,(n:ℝ)*w;0,1])*(!![1,0;-w,1]):Matrix (Fin 2) (Fin 2) ℝ)=_
  norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- Every chosen word with n≥1 is genuinely hyperbolic for w>2. -/
theorem generating_word_hyperbolic (w : ℝ) (hw : 2<w) (n : ℕ) (hn : 1 ≤ n) :
    2 < |Matrix.trace (generatingWord w n).val| := by
  rw [generating_word_trace]
  have hnR : (1:ℝ)≤n:=by exact_mod_cast hn
  have hw2 : 4<w^2:=by nlinarith
  have hprod : 4<(n:ℝ)*w^2 := by nlinarith
  rw [abs_of_neg (by linarith : 2-(n:ℝ)*w^2<0)]
  linarith

/-- The physical period is bounded by an ACTUAL based displacement,
not by the unrelated lower-displacement supplier. -/
lemma generating_word_period_le_displacement (w : ℝ) (n : ℕ)
    (p : ℍ) : translationLength (generatingWord w n)≤dist p (generatingWord w n • p) :=
  translationLength_le_displacement _ p

end WP.V5.Stage1.PantsGeneratingPair
