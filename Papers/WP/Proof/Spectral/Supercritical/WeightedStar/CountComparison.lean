import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.StarMatrix

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset Matrix
open scoped InnerProductSpace
variable {n:ℕ}

def matrixLowCount (A:Matrix (Fin n) (Fin n) ℝ)(hA:A.IsHermitian)(u:ℝ) : ℕ :=
  (univ.filter fun i=>hA.eigenvalues i ≤ u).card

def starLowCount (m0:ℝ)(m κ:Fin n→ℝ)(u:ℝ) : ℕ :=
  matrixLowCount (starMatrix m0 m κ) (starMatrix_hermitian m0 m κ) u

def diagonalRateCount (m κ:Fin n→ℝ)(u:ℝ) : ℕ :=
  matrixLowCount (rateMatrix m κ) (rateMatrix_hermitian m κ) u

lemma starLowCount_le_diagonalRateCount (m0:ℝ)(m κ:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 ≤ m i)(u:ℝ)(hu:0 ≤ u) :
    starLowCount m0 m κ u ≤ diagonalRateCount m κ u := by
  have h:=WP.V5.CoefficientsVolume.GraphCycleLowCount.matrix_low_count_comparison
    (starMatrix_hermitian m0 m κ) (rateMatrix_hermitian m κ) (massInvSqrt m0 m)
    1 u (by norm_num) hu (massInvSqrt_norm_expands m0 m h0 hm) (fun x=>by
      rw [starMatrix_energy,one_mul])
  simpa only [starLowCount,diagonalRateCount,matrixLowCount,one_mul] using h

lemma diagonalRateCount_le_starLowCount (m0:ℝ)(m κ:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 < m i)(u:ℝ)(hu:0 ≤ u) :
    diagonalRateCount m κ u ≤ starLowCount m0 m κ (u/(1-leafFraction m0 m)) := by
  have hr:0 < 1-leafFraction m0 m:=sub_pos.mpr (leafFraction_lt_one m0 m h0 (fun i=>(hm i).le))
  let s:=rootFractionSqrt m0 m
  have hs:0 < s:=rootFractionSqrt_pos m0 m h0 (fun i=>(hm i).le)
  let J:LeafSpace n→ₗ[ℝ]LeafSpace n:=s⁻¹ • massSqrt m0 m
  have hnorm(x:LeafSpace n):‖x‖^2 ≤ ‖J x‖^2:=by
    have hl:=massSqrt_norm_lower m0 m h0 hm x
    rw [←rootFractionSqrt_sq m0 m h0 (fun i=>(hm i).le)] at hl
    have he:‖J x‖^2=‖massSqrt m0 m x‖^2/s^2:=by
      simp only [J,LinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,div_eq_mul_inv]
      ring
    rw [he]
    exact (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith only [hl])
  have henergy(x:LeafSpace n):
      inner ℝ (J x) (Matrix.toEuclideanLin (starMatrix m0 m κ) (J x)) ≤
        (1/(1-leafFraction m0 m))*inner ℝ x (Matrix.toEuclideanLin (rateMatrix m κ) x):=by
    rw [starMatrix_energy]
    change inner ℝ (massInvSqrt m0 m (s⁻¹ • massSqrt m0 m x))
      (Matrix.toEuclideanLin (rateMatrix m κ) (massInvSqrt m0 m (s⁻¹ • massSqrt m0 m x))) ≤ _
    rw [map_smul,massInvSqrt_massSqrt m0 m h0 (fun i=>(hm i).le),map_smul,
      real_inner_smul_left,inner_smul_right,←rootFractionSqrt_sq m0 m h0 (fun i=>(hm i).le)]
    exact le_of_eq (by dsimp [s];ring)
  have h:=WP.V5.CoefficientsVolume.GraphCycleLowCount.matrix_low_count_comparison
    (rateMatrix_hermitian m κ) (starMatrix_hermitian m0 m κ) J
    (1/(1-leafFraction m0 m)) u (by positivity) hu hnorm henergy
  simpa only [starLowCount,diagonalRateCount,matrixLowCount,one_div,div_eq_mul_inv,one_mul,mul_comm] using h

end WP.V5.Spectral.SupercriticalStar
