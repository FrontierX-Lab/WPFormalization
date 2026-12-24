import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.LossTails
import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.KnownSeries

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.HigherOrder WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries

lemma remove_constant_positive (f : PowerSeries ℝ) (hf : psPositive f) :
    psPositive (f-C (constantCoeff f)) := by
  intro n
  by_cases hn : n=0
  · subst n
    simp only [map_sub,PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.constantCoeff_C,sub_self,le_refl]
  · simpa only [map_sub,PowerSeries.coeff_C,ite_eq_right hn,sub_zero] using hf n

lemma weightedLossTail_constant (V : PowerSeries ℝ) (b : ℝ) (first offset : ℕ) (hfirst : 1≤first) :
    constantCoeff (weightedLossTail V b first offset)=0 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff]
  simp [weightedLossTail,show ¬first≤0 by omega]

lemma errorKernel_constants (V : PowerSeries ℝ) (b : ℝ) :
    constantCoeff (errorKernelE V b)=0 ∧ constantCoeff (errorKernelH V b)=0 ∧ constantCoeff (errorKernelG V b)=0 := by
  have hT : constantCoeff (formalExp b)=1 := by simp [formalExp]
  simp [errorKernelE,errorKernelH,errorKernelG,weightedLossTail_constant V b 2 1 (by omega),
    weightedLossTail_constant V b 1 0 le_rfl,hT]

lemma errorKernelE_positive (V : PowerSeries ℝ) (b : ℝ) (hV : psPositive V) (hb : 0≤b) :
    psPositive (errorKernelE V b) :=
  psPositive_mul (psPositive_mul (psPositive_C b hb) (formalExp_positive b hb))
    (psPositive_add (psPositive_mul psPositive_X (psPositive_pow hV 2)) (source_weighted_loss_positive V b 2 1 hV hb))
lemma errorKernelH_positive (V : PowerSeries ℝ) (b : ℝ) (hV : psPositive V) (hb : 0≤b) :
    psPositive (errorKernelH V b) :=
  psPositive_mul (psPositive_mul (psPositive_C b hb) (formalExp_positive b hb)) (source_weighted_loss_positive V b 1 0 hV hb)
lemma errorKernelG_positive (V : PowerSeries ℝ) (b : ℝ) (hV : psPositive V) (hb : 0≤b) :
    psPositive (errorKernelG V b) := by
  have hT : constantCoeff (formalExp b)=1 := by simp [formalExp]
  have hh := remove_constant_positive (formalExp b*V^3) (psPositive_mul (formalExp_positive b hb) (psPositive_pow hV 3))
  have hc : constantCoeff (formalExp b*V^3)=(constantCoeff V)^3 := by rw [map_mul,hT,one_mul,map_pow]
  rw [hc] at hh
  exact psPositive_mul (psPositive_C b hb) hh

lemma errorForcing_positive (V : PowerSeries ℝ) (b δ : ℝ) (hV : psPositive V) (hb : 0≤b) (hδ : 0<δ) :
    psPositive (errorForcing V b δ) := by
  have hQ := psPositive_mul (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hV 2)
  have hR := geometric_inverse_nonnegative (C b*PowerSeries.X*V^2) (by simp) hQ
  have hD := geometric_inverse_nonnegative (C δ⁻¹*PowerSeries.X) (by simp)
    (psPositive_mul (psPositive_C δ⁻¹ (inv_nonneg.mpr hδ.le)) psPositive_X)
  exact psPositive_add (psPositive_mul (psPositive_mul (psPositive_mul (psPositive_C b hb) (psPositive_pow hV 3))
    (formalExp_positive b hb)) (psPositive_pow hR 3)) (psPositive_mul (psPositive_C b hb) hD)

end WP.V5.PolynomialRemainder
