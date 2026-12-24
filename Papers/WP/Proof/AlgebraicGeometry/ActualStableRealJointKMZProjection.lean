import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPureField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGermProjection

/-! The actual forgetful projection acts on the original mixed integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
open ComplexEtale.Forget.Descent
open ComplexEtale.Collision (stable_succ)
open WP.External.TopPairing (insertionCoeff)

namespace KMZ

theorem projection {g n : ℕ} (hs : WP.Stable g n) (h : GermForgetful g n)
    (m : ℕ) (d : Fin n → ℕ) :
    let ht := stable_succ hs
    actualMixed hs (m + 1) d =
      actualIntegral ht (@AtlasUnion.inserted n m d _ (ring ht) (kappa₁ ht) (marked ht)) := by
  obtain ⟨_, _, _, _, _, _, _, _, R, S, F, _, _, U, V, a, b, E, _, _, t, w, L,
    hY, hZ, _, _, hsq⟩ := h
  exact (actualMixed_atlas hs R hY U t a (m + 1) d).trans
    ((log_projection F U V a b t w E hs L hsq m d).trans
      (actual_pairing (stable_succ hs) S hZ V w b _ (AtlasUnion.inserted_natural m d)).symm)

theorem expand_projection {A : Type} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (x y b : A) (m : ℕ) :
    I ((x - y) ^ m * (y ^ 2 * b)) =
      ∑ i : Fin (m + 1), (-1 : ℝ) ^ i.val * (m.choose i.val : ℝ) *
        I (x ^ (m - i.val) * (y ^ (i.val + 2) * b)) := by
  rw [sub_eq_add_neg, add_comm x, add_pow, Finset.sum_mul, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h : (-y) ^ i.val * x ^ (m - i.val) * (m.choose i.val : A) * (y ^ 2 * b) =
      (m.choose i.val) •
        ((-1 : ℝ) ^ i.val • (x ^ (m - i.val) * (y ^ (i.val + 2) * b))) := by
    rw [nsmul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one, pow_add,
      ← neg_one_mul y, mul_pow]
    ring
  rw [h, map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul]
  ring

theorem projection_coefficient (m j : ℕ) (hj : j ≤ m) (x : ℝ) :
    ((-1 : ℝ) ^ j * (m.choose j : ℝ) * x) / m.factorial =
      ((j + 1 : ℕ) : ℝ) * insertionCoeff j * (x / (m - j).factorial) := by
  have hs : ((j + 1 : ℕ) : ℝ) * insertionCoeff j =
      (-1 : ℝ) ^ j / j.factorial := by
    rw [insertionCoeff, Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ (by positivity), pow_add]
    norm_num
  have hf : (m.choose j : ℝ) / m.factorial =
      (1 : ℝ) / j.factorial * (1 / (m - j).factorial) := by
    simpa only [one_pow, ← mul_div_assoc, mul_one] using exponential_weight_split 1 m j hj
  rw [hs, show ((-1 : ℝ) ^ j * (m.choose j : ℝ) * x) / m.factorial =
      (-1 : ℝ) ^ j * x * ((m.choose j : ℝ) / m.factorial) by ring, hf]
  ring

end KMZ

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
