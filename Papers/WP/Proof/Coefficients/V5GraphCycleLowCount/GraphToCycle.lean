import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.DartNorm
import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.MatrixMinMax
import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.ZeroModes

set_option maxHeartbeats 6000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph Finset Matrix

lemma real_matrix_energy {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    inner ℝ x (Matrix.toEuclideanLin A x)=dotProduct x.ofLp (A*ᵥx.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (A*ᵥx.ofLp) (star x.ofLp)=_
  rw [star_trivial,dotProduct_comm]

lemma graph_to_contour_count {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj] (hTG : T≤G)
    (hG : G.Connected) (hT : T.IsTree) {r : V} (p : T.Walk r r) [NeZero p.length]
    (hc : ∀ d : T.Dart,p.darts.count d=1) (u : ℝ) (hu : 0≤u) :
    positiveMatrixEigenvalueCount (G.isHermitian_lapMatrix ℝ) u≤
      positiveMatrixEigenvalueCount (cycleLaplacian_posSemidef p.length).isHermitian (2*u) := by
  let J := contourPullback p
  have hnorm (x : EuclideanSpace ℝ V) : ‖x‖^2≤‖J x‖^2 :=
    contourPullback_norm_ge hT.connected p hc x
  have henergy (x : EuclideanSpace ℝ V) :
      inner ℝ (J x) (Matrix.toEuclideanLin (cycleLaplacian p.length) (J x))≤
        2*inner ℝ x (Matrix.toEuclideanLin (G.lapMatrix ℝ) x) := by
    rw [real_matrix_energy,real_matrix_energy]
    change dotProduct (contourPullback p x).ofLp
      (cycleLaplacian p.length *ᵥ (contourPullback p x).ofLp)≤_
    rw [contourPullback_energy,contour_energy_doubled T p hc]
    exact mul_le_mul_of_nonneg_left (graph_lap_energy_mono G T hTG x.ofLp) (by norm_num)
  have hlow := matrix_low_count_comparison (G.isHermitian_lapMatrix ℝ)
    (cycleLaplacian_posSemidef p.length).isHermitian J 2 u (by norm_num) hu hnorm henergy
  rw [matrix_low_count_eq_positive_add_zero (G.posSemidef_lapMatrix ℝ) u hu,
    matrix_low_count_eq_positive_add_zero (cycleLaplacian_posSemidef p.length) (2*u) (by positivity),
    graph_zero_count_one G hG,cycle_zero_count_one] at hlow
  omega

end WP.V5.CoefficientsVolume.GraphCycleLowCount
