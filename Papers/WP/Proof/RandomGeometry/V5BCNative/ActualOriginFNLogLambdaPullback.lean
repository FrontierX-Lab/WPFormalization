import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSignedVolume

/-! In actual log-lambda ratio coordinates the whole cyclic form is the
matrix of the positive cubic blocks. Its Fenchel–Nielsen pullback only
needs the contractions by the actual cuff twist vectors. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Matrix
open scoped BigOperators

variable {κ η : Type*} [Fintype κ] [DecidableEq κ]

/-- Each column consists of the two actual log-ratio variations per
positive cubic and no radial variation from folded cusp triangles. -/
def actualOriginLogRatioVariationMatrix (v : η → κ → Fin 3 → ℝ) :
    Matrix (Fin 2 × κ) η ℝ :=
  fun p j => if p.1 = 0 then v j p.2 1 - v j p.2 0 else v j p.2 2 - v j p.2 0

theorem actual_origin_log_ratio_variation_pullback_apply
    (v : η → κ → Fin 3 → ℝ) (a b : η) :
    let J := actualOriginLogRatioVariationMatrix v
    (J.transpose * actualOriginLogLambdaMatrix κ * J) a b =
      ∑ t, actualOriginCyclicLogLambdaPair (v a t) (v b t) := by
  intro J
  have hInner (p : Fin 2 × κ) :
      (J.transpose * actualOriginLogLambdaMatrix κ) a p =
        ∑ k : Fin 2, J (k,p.2) a *
          (!![0,-2;2,0] : Matrix (Fin 2) (Fin 2) ℝ) k p.1 := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp [actualOriginLogLambdaMatrix,Matrix.blockDiagonal_apply]
  rw [Matrix.mul_apply,Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro t _
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,-2;2,0]
  have h00 : A 0 0 = 0 := rfl
  have h01 : A 0 1 = -2 := rfl
  have h10 : A 1 0 = 2 := rfl
  have h11 : A 1 1 = 0 := rfl
  simp only [hInner,Fin.sum_univ_two,←show A = !![0,-2;2,0] from rfl,
    h00,h01,h10,h11,J,actualOriginLogRatioVariationMatrix,
    Fin.isValue,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
  rw [actual_origin_log_lambda_cubic_pair]
  ring

omit [DecidableEq κ] in
/-- Equal radial incidences remove exactly the original folded cells. -/
theorem actual_origin_log_lambda_sum_positive {Cell Fold : Type*}
    [Fintype Cell] [Finite Fold] (e : Cell ≃ κ ⊕ Fold) (u v : Cell → Fin 3 → ℝ)
    (hu : ∀ t : Fold, u (e.symm (.inr t)) 1 = u (e.symm (.inr t)) 2)
    (hv : ∀ t : Fold, v (e.symm (.inr t)) 1 = v (e.symm (.inr t)) 2) :
    ∑ t, actualOriginCyclicLogLambdaPair (u t) (v t) =
      ∑ t : κ, actualOriginCyclicLogLambdaPair (u (e.symm (.inl t))) (v (e.symm (.inl t))) := by
  let _ : Fintype Fold := Fintype.ofFinite Fold
  rw [←e.symm.sum_comp (fun t => actualOriginCyclicLogLambdaPair (u t) (v t)),
    Fintype.sum_sum_type]
  simp_rw [actual_origin_log_lambda_folded_pair _ _ (hu _) (hv _)]
  simp only [Finset.sum_const_zero,add_zero]

omit [DecidableEq κ] in
/-- The genuine cuff contractions determine the absolute determinant of
the forward FN-to-log-ratio differential on the original positive tiles. -/
theorem actual_origin_fn_log_ratio_forward_jacobian {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : (ι ⊕ ι) ≃ Fin 2 × κ)
    (v : (ι ⊕ ι) → κ → Fin 3 → ℝ) (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1)
    (hLength : ∀ i j : ι, ∑ t,
      actualOriginCyclicLogLambdaPair (v (.inr i) t) (v (.inl j) t) =
        -(Matrix.diagonal s) i j)
    (hTwist : ∀ i j : ι, ∑ t,
      actualOriginCyclicLogLambdaPair (v (.inr i) t) (v (.inr j) t) = 0) :
    |((actualOriginLogRatioVariationMatrix v).submatrix e id).det| =
      ((2 : ℝ)^Fintype.card κ)⁻¹ := by
  classical
  let J := actualOriginLogRatioVariationMatrix v
  let K := actualOriginLogLambdaMatrix κ
  let F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := J.submatrix e id
  let M := J.transpose * K * J
  let B : Matrix ι ι ℝ := fun i j => M (.inl i) (.inl j)
  have hM (a b : ι ⊕ ι) :
      M a b = ∑ t, actualOriginCyclicLogLambdaPair (v a t) (v b t) :=
    actual_origin_log_ratio_variation_pullback_apply v a b
  have hSkew (a b : ι ⊕ ι) : M a b = -M b a := by
    rw [hM,hM,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold actualOriginCyclicLogLambdaPair
    ring
  have hBlock :
      M = Matrix.fromBlocks B (Matrix.diagonal s) (-Matrix.diagonal s) 0 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · rw [hSkew,hM,hLength,neg_neg,Matrix.fromBlocks_apply₁₂]
      change (Matrix.diagonal s)ᵀ i j = (Matrix.diagonal s) i j
      rw [Matrix.diagonal_transpose]
    · rw [hM,hLength,Matrix.fromBlocks_apply₂₁,Matrix.neg_apply]
    · rw [hM,hTwist,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply]
  have hReindex : F.transpose * K.submatrix e e * F = M := by
    change (J.submatrix e id).transpose * K.submatrix e e * J.submatrix e id = M
    rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    rfl
  have hDet := congrArg Matrix.det hReindex
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_submatrix_equiv_self,
    hBlock,actual_origin_fn_signed_length_twist_det B s hs] at hDet
  let c := (2 : ℝ)^Fintype.card κ
  have hc : 0 < c := by dsimp [c]; positivity
  have hSq : K.det = c^2 := by
    have hRoot := actual_origin_log_lambda_matrix_volume κ
    change Real.sqrt K.det = c at hRoot
    rw [←hRoot,Real.sq_sqrt]
    rw [show K = actualOriginLogLambdaMatrix κ from rfl,
      actualOriginLogLambdaMatrix,Matrix.det_blockDiagonal]
    apply Finset.prod_nonneg
    intro t _
    norm_num [Matrix.det_fin_two]
  have hProd : (|F.det| * c)^2 = 1 := by
    rw [mul_pow,sq_abs,←hSq]
    calc
      _ = F.det * K.det * F.det := by ring
      _ = 1 := hDet
  have hUnit := (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) hc.le) zero_le_one).mp
    (hProd.trans (one_pow 2).symm)
  change |F.det| = c⁻¹
  exact (eq_div_iff hc.ne').2 hUnit |>.trans (one_div c)

end WP.V5.Brownian.BC
