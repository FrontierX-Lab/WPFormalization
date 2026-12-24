import Papers.WP.Proof.Marked.Positivity
import Papers.WP.Proof.Statements.Basic

noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsProof
open Set

/-- The source constant-one exchange on every stable genus. The actual
genus-zero handle is zero, rather than natural subtraction returning genus0. -/
theorem constant_one_genus_exchange_all_stable_proved (P : PsiTheory) (g p : ℕ)
    (hp : 2 ≤ p) (_hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    (if g=0 then 0 else W P (g-1) (p+2) Y) ≤ W P g p Y := by
  by_cases hg : g=0
  · rw [ite_eq_left hg]
    exact W_nonneg P g p (by omega) Y hY
  · rw [ite_eq_right hg]
    exact W_genus_exchange_le P g p (by omega) hp Y hY

/-- Literal twice-label/dimension bookkeeping. The left first summand is
definitionally the public amplitudeLabelParameter; no target leaf is imported. -/
theorem amplitude_label_dimension_identity_proved (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    (2*d.sum+d.length)+2*deficit g d = 3*complexity g d.length := by
  unfold deficit dimension complexity Stable at *
  omega

end WP.V5.FoundationsProof
