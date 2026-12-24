import Papers.WP.Proof.Geometry.EuclideanConvexFan
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

noncomputable section
open Set InnerProductGeometry
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

theorem cross_positive_cone_identity (a b c : ℂ) (hac : cross a c ≠ 0) :
    b = (cross b c / cross a c) • a + (cross a b / cross a c) • c := by
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  all_goals
    field_simp
    dsimp only [cross]
    ring

/-- A real injective tangent map preserves positive-cone angle splitting.
No orientation preservation of the map is assumed. -/
theorem angle_map_eq_add_of_cross_pos (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L)
    (a b c : ℂ) (hab : 0 < cross a b) (hbc : 0 < cross b c) (hac : 0 < cross a c) :
    angle (L a) (L c) = angle (L a) (L b) + angle (L b) (L c) := by
  have hb : b ≠ 0 := by intro he; rw [he, cross_zero_right] at hab; exact lt_irrefl 0 hab
  have hLb : L b ≠ 0 := fun he => hb (hL (he.trans (map_zero L).symm))
  apply angle_eq_angle_add_add_angle_add_of_mem_span hLb
  rw [Submodule.mem_span_pair]
  refine ⟨⟨cross b c / cross a c, (div_pos hbc hac).le⟩,
    ⟨cross a b / cross a c, (div_pos hab hac).le⟩, ?_⟩
  change (cross b c / cross a c) • L a + (cross a b / cross a c) • L c = L b
  simpa only [map_add, map_smul] using
    (congrArg L (cross_positive_cone_identity a b c hac.ne')).symm

/-- The actual angles between an ordered finite family of rays telescope
under every injective real linear tangent map. -/
theorem sum_adjacent_mapped_angles {m : ℕ} (v : Fin (m + 2) → ℂ)
    (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L)
    (h : ∀ i j, i < j → 0 < cross (v i) (v j)) :
    ∑ i : Fin (m + 1), angle (L (v i.castSucc)) (L (v i.succ)) =
      angle (L (v 0)) (L (v (Fin.last (m + 1)))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hsub : ∀ i j : Fin (m + 2), i < j → 0 < cross (v i.castSucc) (v j.castSucc) :=
      fun i j hij => h i.castSucc j.castSucc hij
    have hi := ih (fun i => v i.castSucc) hsub
    simp only [Fin.castSucc_succ] at hi
    rw [hi]
    symm
    apply angle_map_eq_add_of_cross_pos L hL
    · exact h 0 (Fin.last (m + 1)).castSucc (by change (0 : ℕ) < m + 1; omega)
    · exact h (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) (by change m + 1 < m + 2; omega)
    · exact h 0 (Fin.last (m + 2)) (by change (0 : ℕ) < m + 2; omega)

end WP.Geometry.HyperbolicGaussBonnet
