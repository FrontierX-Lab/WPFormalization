import Papers.WP.Proof.Local.NonannularPairPartition.Probability
import Papers.WP.Proof.Local.NonannularPairPartition.Source

/-! Exact ordinary WP mass normalization; the actual cusp volume and
physical area factors are retained without a probability shortcut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.NonannularPairPartition
open WP.External WP.V5.CoefficientsVolume

theorem nonnegative_square_div_nn (s a : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal ((s/a)^2)=ENNReal.ofReal ((a^2)⁻¹)*(ENNReal.ofReal s)^2:=by
  rw [←ENNReal.ofReal_pow hs]
  rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a))]
  congr 1
  rw [div_pow,div_eq_mul_inv,mul_comm]

theorem actual_wp_disjoint_second_moment_normalization
    {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hs : WP.Stable g n) (hn : 0<n)
    (a : ℝ) (ha : 0<a) (D : G.Moduli g n (fun _=>0)→ℝ≥0∞) :
    ENNReal.ofReal ((a^2)⁻¹)*(∫⁻X,D X ∂wpProbability G g n)=
      ENNReal.ofReal (((n : ℝ)/a)^2)*
        (ENNReal.ofReal ((cuspVolume G g n*(n : ℝ)^2)⁻¹)*
          (∫⁻X,D X ∂G.wpMeasure g n (fun _=>0))):=by
  have hnR : (0 : ℝ)<n:=by exact_mod_cast hn
  have hv : 0<cuspVolume G g n:=actual_cusp_volume_positive P G g n hs hn
  have hmass : ENNReal.ofReal (cuspVolume G g n)=G.wpMeasure g n (fun _=>0) univ:=by
    change ENNReal.ofReal ((G.wpMeasure g n (fun _=>0) univ).toReal)=_
    exact ENNReal.ofReal_toReal (G.finite_volume g n (fun _=>0) hs (by simp))
  have hcoef : ENNReal.ofReal ((a^2)⁻¹)*ENNReal.ofReal ((cuspVolume G g n)⁻¹)=
      ENNReal.ofReal (((n : ℝ)/a)^2)*ENNReal.ofReal ((cuspVolume G g n*(n : ℝ)^2)⁻¹):=by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a)),
      ←ENNReal.ofReal_mul (sq_nonneg ((n : ℝ)/a))]
    congr 1
    field_simp
  rw [wpProbability,lintegral_smul_measure,smul_eq_mul,←hmass,
    ←ENNReal.ofReal_inv_of_pos hv,←mul_assoc,hcoef,mul_assoc]

end WP.V5.Stage1.NonannularPairPartition
