import Mathlib

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset Matrix
open scoped InnerProductSpace

lemma matrix_coordinates_action {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) (i : n) :
    hA.eigenvectorBasis.repr (Matrix.toEuclideanLin A x) i=
      hA.eigenvalues i*hA.eigenvectorBasis.repr x i := by
  let b := hA.eigenvectorBasis
  let T := Matrix.toEuclideanLin A
  have hTb (j : n) : T (b j)=hA.eigenvalues j • b j := by
    apply PiLp.ext
    intro k
    change (A*ᵥ(b j).ofLp) k=hA.eigenvalues j*(b j).ofLp k
    exact congrFun (hA.mulVec_eigenvectorBasis j) k
  have hTx : T x=∑ j : n,(b.repr x j*hA.eigenvalues j) • b j := by
    conv_lhs => rw [←b.sum_repr x]
    rw [map_sum]
    simp only [map_smul,hTb,smul_smul]
  change b.repr (T x) i=hA.eigenvalues i*b.repr x i
  rw [hTx]
  simp [map_sum,OrthonormalBasis.repr_self,mul_comm,Pi.single_apply]

lemma matrix_energy_coordinates {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) :
    inner ℝ x (Matrix.toEuclideanLin A x)=
      ∑ i : n,hA.eigenvalues i*(hA.eigenvectorBasis.repr x i)^2 := by
  rw [←hA.eigenvectorBasis.repr.inner_map_map x (Matrix.toEuclideanLin A x),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,matrix_coordinates_action]
  apply sum_congr rfl
  intro i _
  ring

lemma matrix_norm_coordinates {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : EuclideanSpace ℝ n) :
    ‖x‖^2=∑ i : n,(hA.eigenvectorBasis.repr x i)^2 := by
  rw [←hA.eigenvectorBasis.repr.norm_map x,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]

end WP.V5.CoefficientsVolume.GraphCycleLowCount
