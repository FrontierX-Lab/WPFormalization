import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.SpectralCoordinates

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open Finset Matrix

/-- Literal coordinates for the actual matrix eigenvalues below a threshold. -/
def lowExtend {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u : ℝ) : ({i : n // hA.eigenvalues i≤u}→ℝ)→ₗ[ℝ]EuclideanSpace ℝ n := by
  classical
  exact {
    toFun := fun c => WithLp.toLp 2 (fun i => if hi : hA.eigenvalues i≤u then c ⟨i,hi⟩ else 0)
    map_add' := by
      intro c d
      apply PiLp.ext
      intro i
      by_cases hi : hA.eigenvalues i≤u <;> simp [hi]
    map_smul' := by
      intro r c
      apply PiLp.ext
      intro i
      by_cases hi : hA.eigenvalues i≤u <;> simp [hi] }

def lowSynthesis {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u : ℝ) : ({i : n // hA.eigenvalues i≤u}→ℝ)→ₗ[ℝ]EuclideanSpace ℝ n :=
  hA.eigenvectorBasis.repr.symm.toLinearMap.comp (lowExtend hA u)

lemma lowSynthesis_coordinates {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u : ℝ) (c : {i : n // hA.eigenvalues i≤u}→ℝ) (i : n) :
    hA.eigenvectorBasis.repr (lowSynthesis hA u c) i=
      if hi : hA.eigenvalues i≤u then c ⟨i,hi⟩ else 0 := by
  classical
  change hA.eigenvectorBasis.repr (hA.eigenvectorBasis.repr.symm (lowExtend hA u c)) i=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma lowSynthesis_injective {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u : ℝ) : Function.Injective (lowSynthesis hA u) := by
  classical
  intro c d he
  funext i
  have hh := congrArg (fun x => hA.eigenvectorBasis.repr x i.val) he
  simpa only [lowSynthesis_coordinates,dite_eq_left i.property] using hh

lemma lowSynthesis_energy_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u : ℝ) (c : {i : n // hA.eigenvalues i≤u}→ℝ) :
    inner ℝ (lowSynthesis hA u c) (Matrix.toEuclideanLin A (lowSynthesis hA u c))≤
      u*‖lowSynthesis hA u c‖^2 := by
  classical
  rw [matrix_energy_coordinates hA,matrix_norm_coordinates hA,mul_sum]
  apply sum_le_sum
  intro i _
  rw [lowSynthesis_coordinates]
  split_ifs with hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp

def lowProjection {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u : ℝ) : EuclideanSpace ℝ n→ₗ[ℝ]({i : n // hA.eigenvalues i≤u}→ℝ) where
  toFun x i := hA.eigenvectorBasis.repr x i.val
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

end WP.V5.CoefficientsVolume.GraphCycleLowCount
