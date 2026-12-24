import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeLawClosure.NativeProbabilities
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.All

/-! The actual nonroot-leaf law f_m gets its precise tail parameters from
the existing independent BC coefficient input. All normalizations and the
total-vs-nonroot bound shift are proved adapters, not desired limit fields. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.NativeTVApplication
open WP.V5.Brownian.BC.Geometry Common VertexRoot StarFactor ChildLaw RootEnvelope NativeLawClosure


def childTailConstant : ℝ := H (Real.pi/2)*coefficientConstant/Fcrit (Real.pi/2)

theorem childTailConstant_pos : 0<childTailConstant := by
  have hθ : Real.pi/2 ∈ Ico 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  have hH : 0<H (Real.pi/2) := by rw [←legacy_H]; exact WP.V5.BC.criticalH_pos _ hθ
  have hF : 0<Fcrit (Real.pi/2) := NativeQ.ordinaryQ_pos
  have hA : 0<coefficientConstant := by
    unfold coefficientConstant
    exact div_pos WP.firstJ0Zero_pos (by positivity)
  exact div_pos (mul_pos hH hA) hF

theorem ordinaryLeafMass_toReal (n : ℕ) :
    (ordinaryLeafMass n).toReal = xiCrit^n*(treeCoefficient n (Real.pi/2)).toReal/Fcrit (Real.pi/2) := by
  have hξ : 0≤xiCrit := by rw [←legacy_xi]; exact WP.V5.BC.criticalXi_pos.le
  have hF : 0≤Fcrit (Real.pi/2) := NativeQ.ordinaryQ_pos.le
  rw [ordinaryLeafMass_eq_sizeScale,sizeScale]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hξ,ENNReal.toReal_ofReal hF]
  ring

theorem ordinaryLeafMass_regularVariation :
    Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal/(n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 childTailConstant) := by
  have hθ : Real.pi/2 ∈ Ico 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
  have hH : H (Real.pi/2)≠0 := by rw [←legacy_H]; exact (WP.V5.BC.criticalH_pos _ hθ).ne'
  have hF : Fcrit (Real.pi/2)≠0 := NativeQ.ordinaryQ_pos.ne'
  have hA : coefficientConstant≠0 := by
    unfold coefficientConstant
    exact div_ne_zero WP.firstJ0Zero_pos.ne' (by positivity)
  have hs := tree_coefficient_asymptotic_and_uniform_bound.1 (Real.pi/2) hθ
  have hlim := (tendsto_const_nhds (x := childTailConstant)).mul hs
  have hlim' : Tendsto (fun n : ℕ => childTailConstant *
      (xiCrit^n*(treeCoefficient n (Real.pi/2)).toReal /
        (H (Real.pi/2)*coefficientConstant*(n:ℝ)^(-3/2:ℝ)))) atTop (𝓝 childTailConstant) := by
    simpa only [mul_one] using hlim
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hp : (n:ℝ)^(-((3:ℝ)/2))≠0 := (Real.rpow_pos_of_pos hnR _).ne'
  rw [ordinaryLeafMass_toReal]
  unfold childTailConstant
  field_simp [hH,hF,hA,hp]

theorem ordinaryLeafMass_uniform_power_bound : ∃ C : ℝ, 0<C ∧
    ∀ m : ℕ, 0 < m → ordinaryLeafMass m ≤ ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := by
  obtain ⟨C,hC,hTotal⟩ := tree_coefficient_asymptotic_and_uniform_bound.2
  refine ⟨C,hC,nonroot_tail_of_total_tail C hC.le ?_⟩
  simpa only [neg_div] using hTotal (Real.pi/2) (by constructor <;> linarith [Real.pi_pos])

end WP.V5.Brownian.BC.NativeTVApplication
