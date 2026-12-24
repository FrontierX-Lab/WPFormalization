import Papers.WP.Proof.HigherOrder.V5SourceNormalizedPhaseBounds
import Papers.WP.Proof.HigherOrder.V5SourceRealOptimalComparison

set_option maxHeartbeats 1400000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_centered_model_formula (g p k : ℕ) (L : ℕ → ℂ → ℂ)
    (S Bc Yc : ℂ → ℂ) (κ x σ : ℝ) (w : ℂ)
    (hbase : (markedModel g p 0/Real.pi:ℂ) ≠ 0) (hB : Bc x ≠ 0)
    (hP : finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x) ≠ 0)
    (hsaddle : (k:ℝ) = (complexity g p:ℝ)*Psi x) :
    sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k w =
      Complex.exp ((complexity g p:ℂ)*(S ((x:ℂ)*Complex.exp (w/(σ:ℂ)))-S x-
        (Psi x:ℂ)*w/(σ:ℂ)))*
      (Bc ((x:ℂ)*Complex.exp (w/(σ:ℂ)))/Bc x)*
      (finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊
        (Yc ((x:ℂ)*Complex.exp (w/(σ:ℂ))))/
        finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x)) := by
  have hk : (k:ℂ) = (complexity g p:ℂ)*(Psi x:ℂ) := by exact_mod_cast hsaddle
  have he : Complex.exp ((complexity g p:ℂ)*(S ((x:ℂ)*Complex.exp (w/(σ:ℂ)))-S x-
        (Psi x:ℂ)*w/(σ:ℂ))) =
      Complex.exp (-(k:ℂ)*w/(σ:ℂ))*
        Complex.exp ((complexity g p:ℂ)*S ((x:ℂ)*Complex.exp (w/(σ:ℂ))))/
        Complex.exp ((complexity g p:ℂ)*S x) := by
    rw [←Complex.exp_add,←Complex.exp_sub,hk]
    congr 1
    ring
  have hM0 : (markedModel g p 0:ℂ) ≠ 0 := (div_ne_zero_iff.mp hbase).1
  unfold sourceCentered sourceFiniteModel
  dsimp only
  rw [he]
  field_simp [hM0,hB,hP]
  simp only [Complex.ofReal_natCast,mul_comm]
  ring

lemma source_centered_real_error_identity (F M : ℂ → ℂ) (x σ : ℝ) (k : ℕ)
    (hxF : F x ≠ 0) (hxM : M x ≠ 0) (u : ℝ)
    (htM : M ((x*Real.exp (u/σ):ℝ):ℂ) ≠ 0) :
    sourceCentered F x σ k u = sourceCentered M x σ k u*
      (1+(F ((x*Real.exp (u/σ):ℝ):ℂ)/M ((x*Real.exp (u/σ):ℝ):ℂ)-1))/
      (1+(F x/M x-1)) := by
  have ht : (x:ℂ)*Complex.exp ((u:ℂ)/(σ:ℂ)) = ((x*Real.exp (u/σ):ℝ):ℂ) := by
    rw [←Complex.ofReal_div,←Complex.ofReal_exp,←Complex.ofReal_mul]
  simp only [show ∀ z : ℂ, 1+(z-1)=z by intro z;ring,sourceCentered,ht]
  field_simp

lemma source_centered_marked_eq (P : PsiTheory) (g p k : ℕ) (x σ : ℝ) :
    sourceCentered (sourceMarkedFunction P g p) x σ k = centeredMarkedGenerating P g p k x σ := by
  funext w
  unfold sourceCentered sourceMarkedFunction centeredMarkedGenerating
  ring

lemma source_centered_marked_domination (P : PsiTheory) (g p k : ℕ) (hp : 1 ≤ p)
    (hs : Stable g p) (x σ : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical)
    (w : ℂ) (hwt : x*Real.exp (w.re/σ) ∈ Ico (0:ℝ) xCritical) :
    ‖sourceCentered (sourceMarkedFunction P g p) x σ k w‖ ≤
      ‖sourceCentered (sourceMarkedFunction P g p) x σ k (w.re:ℂ)‖ := by
  rw [source_centered_marked_eq]
  exact centeredMarkedGenerating_norm_domination P g p k hp hs x σ hx w hwt

end WP.HigherOrder.V5
