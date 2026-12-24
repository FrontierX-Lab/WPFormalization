import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.LegacyLikelihood
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Actual BC tree angle cells are nested in their incoming parameter.
Consequently every fixed-N coefficient is antitone in theta. This concerns
the actual tree series F, never the WP volume Phi series. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.CompactCoefficient
open Common

theorem admissible_incoming_mono (θ φ : ℝ) (hθ : 0≤θ) (hθφ : θ≤φ)
    (s : Shape) (x : Coordinates s) (hφ : Admissible φ s x) : Admissible θ s x := by
  cases s with
  | nil => exact ⟨hθ,lt_of_le_of_lt hθφ hφ.2⟩
  | node u l r =>
    cases u
    exact ⟨hθ,lt_of_le_of_lt hθφ hφ.2.1,lt_of_le_of_lt hθφ hφ.2.2.1,hφ.2.2.2⟩

theorem treeCoefficient_incoming_le (N : ℕ) (θ φ : ℝ) (hθ : 0≤θ) (hθφ : θ≤φ) :
    treeCoefficient N φ≤treeCoefficient N θ := by
  classical
  unfold treeCoefficient
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs : s.numLeaves=N
  · simp only [hs,↓reduceIte,cellMeasure,Measure.restrict_apply_univ]
    exact measure_mono (fun x hx => admissible_incoming_mono θ φ hθ hθφ s x hx)
  · simp only [hs,↓reduceIte]
    exact le_rfl

theorem treeCoefficient_toReal_incoming_le (N : ℕ) (θ φ : ℝ) (hθ : 0≤θ) (hθφ : θ≤φ) :
    (treeCoefficient N φ).toReal≤(treeCoefficient N θ).toReal := by
  apply ENNReal.toReal_mono _ (treeCoefficient_incoming_le N θ φ hθ hθφ)
  rw [←legacy_treeCoefficient]
  exact (WP.V5.BC.treeCoefficient_lt_top θ N).ne

def scaledTreeCoefficient (N : ℕ) (θ : ℝ) : ℝ :=
  xiCrit^N*(treeCoefficient N θ).toReal/(coefficientConstant*(N:ℝ)^(-((3:ℝ)/2)))

theorem coefficientConstant_pos : 0<coefficientConstant := by
  unfold coefficientConstant
  exact div_pos WP.firstJ0Zero_pos (by positivity)

theorem scaledTreeCoefficient_antitone (N : ℕ) : AntitoneOn (scaledTreeCoefficient N) (Ici 0) := by
  intro θ hθ φ hφ hθφ
  have hξ : 0≤xiCrit := by rw [←legacy_xi]; exact WP.V5.BC.criticalXi_pos.le
  have hscalar : 0≤xiCrit^N/(coefficientConstant*(N:ℝ)^(-((3:ℝ)/2))) :=
    div_nonneg (pow_nonneg hξ _) (mul_nonneg coefficientConstant_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc
    _ = (xiCrit^N/(coefficientConstant*(N:ℝ)^(-((3:ℝ)/2))))*(treeCoefficient N φ).toReal := by
      unfold scaledTreeCoefficient
      ring
    _ ≤ (xiCrit^N/(coefficientConstant*(N:ℝ)^(-((3:ℝ)/2))))*(treeCoefficient N θ).toReal :=
      mul_le_mul_of_nonneg_left (treeCoefficient_toReal_incoming_le N θ φ hθ hθφ) hscalar
    _ = _ := by unfold scaledTreeCoefficient; ring

end WP.V5.Brownian.BC.CompactCoefficient
