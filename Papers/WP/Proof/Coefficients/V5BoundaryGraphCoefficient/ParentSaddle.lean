import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Complexity

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.BoundaryGraph
open Set RandomGeometry

lemma literal_parent_saddle_spec (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n) :
    primitiveSaddleX g n ∈ Ioo (0 : ℝ) xCritical ∧
      (2*(g : ℝ) - 1)*Psi (primitiveSaddleX g n) = (n : ℝ) - 1 := by
  have hh : 0 < 2*(g : ℝ) - 1 := by
    have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast (show 0 < n - 1 by omega)
  have hs := Analysis.physicalDensitySaddle_spec (m/(2*(g : ℝ) - 1)) (div_pos hm hh)
  have he : XR (densityY (2*(m/(2*(g : ℝ) - 1)))) = primitiveSaddleX g n := by
    unfold primitiveSaddleX
    dsimp only [m]
    congr 2
    ring
  rw [he] at hs
  refine ⟨hs.1,?_⟩
  rw [hs.2,mul_div_cancel₀ _ hh.ne']
  dsimp only [m]
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]

end WP.V5.Stage1.BoundaryGraph
