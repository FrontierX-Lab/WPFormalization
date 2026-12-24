import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.SpectralHighSpace

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Matrix Finset

/-- Actual finite-dimensional min--max count comparison, before removing zero modes. -/
theorem matrix_low_count_comparison {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (J : EuclideanSpace ℝ n→ₗ[ℝ]EuclideanSpace ℝ m)
    (K u : ℝ) (hK : 0≤K) (hu : 0≤u)
    (hnorm : ∀ x : EuclideanSpace ℝ n,‖x‖^2≤‖J x‖^2)
    (henergy : ∀ x : EuclideanSpace ℝ n,
      inner ℝ (J x) (Matrix.toEuclideanLin B (J x))≤K*inner ℝ x (Matrix.toEuclideanLin A x)) :
    (univ.filter (fun i : n => hA.eigenvalues i≤u)).card≤
      (univ.filter (fun j : m => hB.eigenvalues j≤K*u)).card := by
  classical
  let F := (lowProjection hB (K*u)).comp (J.comp (lowSynthesis hA u))
  have hker (c : {i : n // hA.eigenvalues i≤u}→ℝ) (hc : F c=0) : c=0 := by
    by_contra hcn
    let x := lowSynthesis hA u c
    have hx : x≠0 := by
      intro hz
      apply hcn
      apply lowSynthesis_injective hA u
      exact hz.trans (map_zero (lowSynthesis hA u)).symm
    have hy : J x≠0 := by
      intro hz
      have hh := hnorm x
      rw [hz,norm_zero,zero_pow (by decide : 2≠0)] at hh
      exact (not_le_of_gt (pow_pos (norm_pos_iff.mpr hx) 2)) hh
    have hzero (j : m) (hj : hB.eigenvalues j≤K*u) : hB.eigenvectorBasis.repr (J x) j=0 := by
      exact congrFun hc ⟨j,hj⟩
    have hgt := high_coordinates_energy_gt hB (K*u) (J x) hy hzero
    have hlow := lowSynthesis_energy_le hA u c
    have hup : inner ℝ (J x) (Matrix.toEuclideanLin B (J x))≤(K*u)*‖J x‖^2 := by
      calc
        _≤K*inner ℝ x (Matrix.toEuclideanLin A x) := henergy x
        _≤K*(u*‖x‖^2) := mul_le_mul_of_nonneg_left hlow hK
        _=(K*u)*‖x‖^2 := by ring
        _≤(K*u)*‖J x‖^2 := mul_le_mul_of_nonneg_left (hnorm x) (mul_nonneg hK hu)
    exact (not_lt_of_ge hup) hgt
  have hinj : Function.Injective F := by
    intro c d he
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,he,sub_self]
  have hdim := LinearMap.finrank_le_finrank_of_injective (f:=F) hinj
  simpa [Fintype.card_subtype] using hdim

end WP.V5.CoefficientsVolume.GraphCycleLowCount
