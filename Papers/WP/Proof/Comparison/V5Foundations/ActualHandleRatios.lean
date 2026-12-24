import Papers.WP.Proof.Marked.SingleMarkingProfile
import Papers.WP.Proof.Marked.Positivity
/-! Literal closed-parameter handle inequalities. Constants precede genus
and parameter, and the one-marking estimate retains its two ratio factors. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHandleProof
open Set

lemma child_cusp_ratio_uniform : ∃ C : ℝ, 0 < C ∧ ∀ P : PsiTheory,
    ∀ g ≥ 2, ∀ q ≥ 2, ∀ Y ∈ Icc (0:ℝ) y₀,
      W P (g-1) q Y ≤ C/(g:ℝ)*W P (g-1) (q+1) Y := by
  obtain ⟨C,hC,hb⟩ := W_cusp_uniform_bound
  refine ⟨C,hC,?_⟩
  intro P g hg q hq Y hY
  have hs : Stable (g-1) q := by unfold Stable;omega
  have hgpos : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hh : (g:ℝ) ≤ complexity (g-1) q := by
    exact_mod_cast (show g ≤ complexity (g-1) q by unfold complexity;omega)
  have hw := W_nonneg P (g-1) q (by omega) Y hY
  have hi := (mul_le_mul_of_nonneg_right hh hw).trans (hb P (g-1) q hs Y hY)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hgpos).2 (by nlinarith [hi])

theorem fixed_marking_handle_ratio_proved (P : PsiTheory) (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      W P (g-1) (p+1) Y/W P g p Y ≤
        C/(g:ℝ)*(W P (g-1) (p+2) Y/W P g p Y) ∧
      W P (g-1) (p+1) Y/W P g p Y ≤ C/(g:ℝ) := by
  obtain ⟨C,hC,hb⟩ := child_cusp_ratio_uniform
  refine ⟨C,hC,2,le_rfl,?_⟩
  intro g hg Y hY
  have hw : 0 < W P g p Y := W_pos P g p (by omega) (by unfold Stable;omega) Y hY
  have hi := hb P g hg (p+1) (by omega) Y hY
  rw [show p+1+1=p+2 by omega] at hi
  have hfirst : W P (g-1) (p+1) Y/W P g p Y ≤
      C/(g:ℝ)*(W P (g-1) (p+2) Y/W P g p Y) := by
    calc
      _ ≤ (C/(g:ℝ)*W P (g-1) (p+2) Y)/W P g p Y := div_le_div_of_nonneg_right hi hw.le
      _ = _ := by ring
  refine ⟨hfirst,?_⟩
  have hex : W P (g-1) (p+2) Y/W P g p Y ≤ 1 :=
    (div_le_one hw).2 (W_genus_exchange_le P g p (by omega) hp Y hY)
  exact hfirst.trans (by simpa using mul_le_mul_of_nonneg_left hex (show 0 ≤ C/(g:ℝ) by positivity))

theorem one_marking_handle_recovery_proved (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      W P (g-1) 2 Y/W P g 1 Y ≤
        C/(g:ℝ)^2*(W P (g-1) 4 Y/W P g 2 Y)*(W P g 2 Y/W P g 1 Y) ∧
      W P (g-1) 2 Y/W P g 1 Y ≤ C/(g:ℝ) := by
  obtain ⟨C,hC,hb⟩ := child_cusp_ratio_uniform
  obtain ⟨D,hD,G,hInv⟩ := W_one_cusp_inverse_uniform P
  let B := C^2*(D+1)
  have hB : 0 < B := by dsimp [B];positivity
  refine ⟨B,hB,max G 2,le_max_right _ _,?_⟩
  intro g hg Y hY
  have hg2 : 2 ≤ g := (le_max_right _ _).trans hg
  have hgg : G ≤ g := (le_max_left _ _).trans hg
  have hgp : (0:ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hw1 : 0 < W P g 1 Y := W_pos P g 1 le_rfl (by unfold Stable;omega) Y hY
  have hw2 : 0 < W P g 2 Y := W_pos P g 2 (by norm_num) (by unfold Stable;omega) Y hY
  have h24 : W P (g-1) 2 Y ≤ C^2/(g:ℝ)^2*W P (g-1) 4 Y := by
    calc
      _ ≤ C/(g:ℝ)*W P (g-1) 3 Y := hb P g hg2 2 le_rfl Y hY
      _ ≤ C/(g:ℝ)*(C/(g:ℝ)*W P (g-1) 4 Y) :=
        mul_le_mul_of_nonneg_left (hb P g hg2 3 (by norm_num) Y hY) (by positivity)
      _ = _ := by ring
  have hsmall : C^2 ≤ B := by dsimp [B];nlinarith [sq_nonneg C]
  have hfirstC : W P (g-1) 2 Y/W P g 1 Y ≤
      C^2/(g:ℝ)^2*(W P (g-1) 4 Y/W P g 2 Y)*(W P g 2 Y/W P g 1 Y) := by
    calc
      _ ≤ (C^2/(g:ℝ)^2*W P (g-1) 4 Y)/W P g 1 Y := div_le_div_of_nonneg_right h24 hw1.le
      _ = _ := by field_simp
  have hfirst : W P (g-1) 2 Y/W P g 1 Y ≤
      B/(g:ℝ)^2*(W P (g-1) 4 Y/W P g 2 Y)*(W P g 2 Y/W P g 1 Y) := by
    apply hfirstC.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsmall (sq_nonneg _))
      (div_nonneg (W_nonneg P (g-1) 4 (by norm_num) Y hY) hw2.le)) (div_nonneg hw2.le hw1.le)
  refine ⟨hfirst,?_⟩
  have hex := W_genus_exchange_le P g 2 (by omega) (by norm_num) Y hY
  have hInv' := hInv g hgg Y hY
  have hbound : W P (g-1) 2 Y ≤ C^2*D/(g:ℝ)*W P g 1 Y := by
    calc
      _ ≤ C^2/(g:ℝ)^2*W P (g-1) 4 Y := h24
      _ ≤ C^2/(g:ℝ)^2*W P g 2 Y := mul_le_mul_of_nonneg_left hex (by positivity)
      _ ≤ C^2/(g:ℝ)^2*(D*(g:ℝ)*W P g 1 Y) := mul_le_mul_of_nonneg_left hInv' (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ (C^2*D/(g:ℝ)*W P g 1 Y)/W P g 1 Y := div_le_div_of_nonneg_right hbound hw1.le
    _ = C^2*D/(g:ℝ) := mul_div_cancel_right₀ _ hw1.ne'
    _ ≤ B/(g:ℝ) := div_le_div_of_nonneg_right (by dsimp [B];nlinarith [sq_nonneg C]) hgp.le

end WP.V5.FoundationsHandleProof
