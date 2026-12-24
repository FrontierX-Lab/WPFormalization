import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ActualSuprema
import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ErrorPositivity

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.HigherOrder WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries

lemma actual_error_representatives_with_bound (P : PsiTheory) (M : ℕ) (D B : ℝ) (hD : 0≤D) (hB : 0≤B)
    (hb : ∀ row L,rawRemainderSup P M L row≤ENNReal.ofReal (D*B^L)) :
    RepresentsRemainderSup P M (actualErrorSeries P M) ∧
      (∀ row,constantCoeff (actualErrorSeries P M row)=0) ∧
      ∀ row L,0≤PowerSeries.coeff L (actualErrorSeries P M row) ∧
        PowerSeries.coeff L (actualErrorSeries P M row)≤D*B^L := by
  have hf (row) (L) : rawRemainderSup P M L row≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb row L)
  have ha := actual_error_series_represents P M hf
  refine ⟨ha,actual_error_series_constant P M,?_⟩
  intro row L
  refine ⟨(ha row L).2.1,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD (pow_nonneg hB L))).1
  rw [(ha row L).2.2]
  exact hb row L

lemma forcing_geometric_lower (V : PowerSeries ℝ) (b δ : ℝ) (hV : psPositive V) (hb : 0≤b) (_hδ : 0<δ) :
    ∀ L, b*δ⁻¹^L≤PowerSeries.coeff L (errorForcing V b δ) := by
  have hQ := psPositive_mul (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hV 2)
  have hR := geometric_inverse_nonnegative (C b*PowerSeries.X*V^2) (by simp) hQ
  have hfirst := psPositive_mul (psPositive_mul (psPositive_mul (psPositive_C b hb) (psPositive_pow hV 3))
    (formalExp_positive b hb)) (psPositive_pow hR 3)
  intro L
  rw [errorForcing,map_add]
  have hsecond : PowerSeries.coeff L (C b*(1-C δ⁻¹*PowerSeries.X)⁻¹)=b*δ⁻¹^L :=
    knownCoefficient_coefficient b δ⁻¹ L
  rw [hsecond]
  linarith [hfirst L]

lemma error_rows_of_forcing (a : FourSeries) (V : PowerSeries ℝ) (b δ : ℝ)
    (ha : ∀ row,psPositive (a row)) (hV : psPositive V) (hb : 0≤b)
    (hforce : ∀ row,seriesLE (a row) (errorForcing V b δ)) : RemainderFourInequalities a V b δ := by
  have htotal : psPositive (totalErrorSeries a) :=
    psPositive_add (psPositive_add (psPositive_add (ha .profile) (ha .cusp)) (ha .genus)) (ha .descent)
  have hE := psPositive_mul (errorKernelE_positive V b hV hb) htotal
  have hH := psPositive_mul (errorKernelH_positive V b hV hb) htotal
  have hG := psPositive_mul (errorKernelG_positive V b hV hb) htotal
  have hP := psPositive_mul (psPositive_C b hb) (ha .profile)
  have hCH := psPositive_mul (psPositive_C b hb) (psPositive_add (ha .genus) (ha .cusp))
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    have hh := hforce .profile n
    simpa only [map_add] using hh.trans (le_add_of_nonneg_right (hE n))
  · intro n
    have hh := hforce .cusp n
    simpa only [map_add] using hh.trans (le_add_of_nonneg_right (hP n))
  · intro n
    have hh := hforce .genus n
    have he := hh.trans (le_add_of_nonneg_right (add_nonneg (hP n) (hH n)))
    simpa only [map_add,add_assoc] using he
  · intro n
    have hh := hforce .descent n
    have he := hh.trans (le_add_of_nonneg_right (add_nonneg (hCH n) (hG n)))
    simpa only [map_add,add_assoc] using he

lemma total_error_linear_of_forcing (a : FourSeries) (V : PowerSeries ℝ) (b δ : ℝ)
    (ha : ∀ row,psPositive (a row)) (hV : psPositive V) (hb : 0≤b)
    (hforce : ∀ row,seriesLE (a row) (errorForcing V b δ)) :
    seriesLE (totalErrorSeries a) (C 4*errorForcing V b δ+
      C 4*(errorKernelE V b+errorKernelH V b+errorKernelG V b)*totalErrorSeries a) := by
  have htotal : psPositive (totalErrorSeries a) :=
    psPositive_add (psPositive_add (psPositive_add (ha .profile) (ha .cusp)) (ha .genus)) (ha .descent)
  have hK := psPositive_add (psPositive_add (errorKernelE_positive V b hV hb) (errorKernelH_positive V b hV hb))
    (errorKernelG_positive V b hV hb)
  have hprod := psPositive_mul (psPositive_mul (psPositive_C 4 (by norm_num)) hK) htotal
  intro n
  have h0 := hforce .profile n
  have h1 := hforce .cusp n
  have h2 := hforce .genus n
  have h3 := hforce .descent n
  rw [map_add,PowerSeries.coeff_C_mul]
  have hh := hprod n
  simp only [totalErrorSeries] at hh
  simp only [totalErrorSeries,map_add]
  linarith

end WP.V5.PolynomialRemainder
