import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.NormalizedMass
import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.MatrixMinMax

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset Matrix
open scoped InnerProductSpace
variable {n:ℕ}

/-- The source collar conductance divided by retained leaf area. -/
def leafRate (m κ:Fin n→ℝ)(i:Fin n) : ℝ := κ i/m i

def rateMatrix (m κ:Fin n→ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (leafRate m κ)
def inverseMassMatrix (m0:ℝ)(m:Fin n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (massInvSqrt m0 m)
/-- The actual star constants-quotient operator, expressed in Euclidean mass
coordinates. Its identification with physical mass and energy is proved below. -/
def starMatrix (m0:ℝ)(m κ:Fin n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (inverseMassMatrix m0 m)ᵀ*rateMatrix m κ*inverseMassMatrix m0 m

lemma rateMatrix_hermitian (m κ:Fin n→ℝ) : (rateMatrix m κ).IsHermitian := by
  exact isHermitian_diagonal_iff.mpr (fun _=>IsSelfAdjoint.all _)

lemma starMatrix_hermitian (m0:ℝ)(m κ:Fin n→ℝ) : (starMatrix m0 m κ).IsHermitian := by
  simpa only [starMatrix,conjTranspose_eq_transpose_of_trivial] using
    isHermitian_conjTranspose_mul_mul (inverseMassMatrix m0 m) (rateMatrix_hermitian m κ)

lemma inverseMassMatrix_action (m0:ℝ)(m:Fin n→ℝ)(x:LeafSpace n) :
    inverseMassMatrix m0 m *ᵥx.ofLp=(massInvSqrt m0 m x).ofLp := by
  exact congrArg (fun F:LeafSpace n→ₗ[ℝ]LeafSpace n=>(F x).ofLp)
    (Matrix.toEuclideanLin.apply_symm_apply (massInvSqrt m0 m))

lemma rateMatrix_energy (m κ:Fin n→ℝ)(x:LeafSpace n) :
    inner ℝ x (Matrix.toEuclideanLin (rateMatrix m κ) x)=∑i,leafRate m κ i*(x i)^2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  change x.ofLp ⬝ᵥ (rateMatrix m κ *ᵥ x.ofLp)=_
  simp only [rateMatrix,mulVec_diagonal,dotProduct]
  apply sum_congr rfl
  intro i _
  ring

lemma starMatrix_energy (m0:ℝ)(m κ:Fin n→ℝ)(x:LeafSpace n) :
    inner ℝ x (Matrix.toEuclideanLin (starMatrix m0 m κ) x)=
      inner ℝ (massInvSqrt m0 m x) (Matrix.toEuclideanLin (rateMatrix m κ) (massInvSqrt m0 m x)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  conv_lhs => rw [dotProduct_comm]
  conv_rhs => rw [dotProduct_comm]
  change x.ofLp ⬝ᵥ (starMatrix m0 m κ *ᵥ x.ofLp)=
    (massInvSqrt m0 m x).ofLp ⬝ᵥ (rateMatrix m κ *ᵥ (massInvSqrt m0 m x).ofLp)
  simp only [starMatrix,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,inverseMassMatrix_action]

/-- A genuine representative on ALL physical star vertices, including the root. -/
def starRepresentative (m0:ℝ)(m:Fin n→ℝ)(x:LeafSpace n) : Option (Fin n)→ℝ :=
  centeredValue m0 m (denormalizeLeaves m (massInvSqrt m0 m x))

lemma starRepresentative_mean_zero (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(x:LeafSpace n) :
    m0*starRepresentative m0 m x none+∑i,m i*starRepresentative m0 m x (some i)=0 :=
  centeredValue_mean m0 m _ (totalMass_pos m0 m h0 hm).ne'

lemma starRepresentative_mass (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 < m i)(x:LeafSpace n) :
    starMass m0 m (starRepresentative m0 m x)=‖x‖^2 := by
  rw [starRepresentative,centeredValue_mass m0 m _ (totalMass_pos m0 m h0 (fun i=>(hm i).le)).ne',
    ←massSqrt_normalized_mass m0 m _ h0 (fun i=>(hm i).le),normalize_denormalize m hm,
    massSqrt_massInvSqrt m0 m h0 (fun i=>(hm i).le)]

lemma starRepresentative_energy (m0:ℝ)(m κ:Fin n→ℝ)(hm:∀i,0 < m i)(x:LeafSpace n) :
    starEnergy κ (starRepresentative m0 m x)=
      inner ℝ x (Matrix.toEuclideanLin (starMatrix m0 m κ) x) := by
  rw [starRepresentative,centeredValue_energy,starMatrix_energy,rateMatrix_energy]
  unfold quotientEnergy
  apply sum_congr rfl
  intro i _
  simp only [denormalizeLeaves,leafRate,div_pow,Real.sq_sqrt (hm i).le]
  ring

end WP.V5.Spectral.SupercriticalStar
