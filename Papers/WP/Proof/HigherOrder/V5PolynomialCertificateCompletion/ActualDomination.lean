import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.SourceComparison

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open WP.HigherOrder WP.Majorant WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem barFour_positive (a : FourSeries) (ha : ∀ row, psPositive (a row)) :
    ∀ row, psPositive (barFour a row) := by
  intro row
  cases row
  · exact ha .profile
  · exact ha .cusp
  · exact ha .genus
  · exact barGenus_positive a ha

theorem tailFour_positive (a : FourSeries) (ha : ∀ row, psPositive (a row))
    (ha0 : ∀ row, constantCoeff (a row)=1) : ∀ i, psPositive (tailFour a i) := by
  intro i
  fin_cases i
  · exact positive_unit_tail _ (ha .profile) (ha0 .profile)
  · exact positive_unit_tail _ (ha .cusp) (ha0 .cusp)
  · exact positive_unit_tail _ (ha .genus) (ha0 .genus)
  · exact positive_unit_tail _ (ha .descent) (ha0 .descent)

theorem actual_four_subsolution (a : FourSeries) (ha : ∀ row, psPositive (a row))
    (ha0 : ∀ row, constantCoeff (a row)=1) (b1 b2 b3 b4 : ℝ)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hfour : CoefficientFourInequalities a b1 b2 b3 b4) :
    ∀ i j, 1 ≤ j → PowerSeries.coeff j (tailFour (barFour a) i) ≤
      WP.substitutionCoeff (exactFourMap (fourMajorantBase b1 b2 b3 b4) i) (tailFour (barFour a)) j := by
  have hz : ∀ i, PowerSeries.coeff 0 (tailFour (barFour a) i)=0 := tailFour_zero (barFour a) (barFour_constant a ha0)
  intro i j hj
  rw [← mvSubstitution_coeff _ _ hz j,mvSubstitution_fourMap _ _ hz,unitFour_tailFour]
  exact four_inequalities_enlarged a ha ha0 b1 b2 b3 b4 hb1 hb2 hb3 hb4 hfour i j hj

theorem actual_four_domination (a star : FourSeries) (ha : ∀ row, psPositive (a row))
    (ha0 : ∀ row, constantCoeff (a row)=1) (b1 b2 b3 b4 : ℝ)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hfour : CoefficientFourInequalities a b1 b2 b3 b4)
    (hstar : CoefficientFourSystem (fourMajorantBase b1 b2 b3 b4) star) :
    ∀ row j, PowerSeries.coeff j (a row) ≤ PowerSeries.coeff j (star row) := by
  let b := fourMajorantBase b1 b2 b3 b4
  have hz : ∀ i, PowerSeries.coeff 0 (tailFour (barFour a) i)=0 := tailFour_zero (barFour a) (barFour_constant a ha0)
  have hstar0 := tailFour_zero star hstar.1
  have hfixed : WP.formalFixedPoint (exactFourMap b) (tailFour star) := by
    apply (unitFour_system_iff b _ hstar0).1
    rw [unitFour_tailFour]
    exact hstar
  have hdom := real_subsolution_domination (exactFourMap b)
    (exactFourMap_positive b (by linarith [(fourMajorantBase_bounds b1 b2 b3 b4).1]))
    (exactFourMap_triangular b) (tailFour star) (tailFour (barFour a)) hstar0 hz hfixed
    (tailFour_positive _ (barFour_positive a ha) (barFour_constant a ha0))
    (actual_four_subsolution a ha ha0 b1 b2 b3 b4 hb1 hb2 hb3 hb4 hfour)
  have hbar : ∀ row j, PowerSeries.coeff j (barFour a row) ≤ PowerSeries.coeff j (star row) := by
    intro row j
    rw [← unitFour_tailFour (barFour a),← unitFour_tailFour star]
    simp only [unitFour,map_add]
    exact add_le_add le_rfl (hdom (rowIndex row) j)
  intro row j
  apply le_trans (b := PowerSeries.coeff j (barFour a row)) _ (hbar row j)
  cases row
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · simp only [barFour,barGenus,PowerSeries.coeff_mk]
    exact le_max_right _ _

theorem four_inequalities_have_exact_analytic_majorant (a : FourSeries)
    (ha : ∀ row, psPositive (a row)) (ha0 : ∀ row, constantCoeff (a row)=1)
    (b1 b2 b3 b4 : ℝ) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hb4 : 0 ≤ b4)
    (hfour : CoefficientFourInequalities a b1 b2 b3 b4) :
    ∃ (star : FourSeries) (C B : ℝ), 0<C ∧ 0<B ∧
      CoefficientFourSystem (fourMajorantBase b1 b2 b3 b4) star ∧
      (∀ other, CoefficientFourSystem (fourMajorantBase b1 b2 b3 b4) other → other=star) ∧
      FourSeriesAnalyticNearZero star ∧
      (∀ row j, 0 ≤ PowerSeries.coeff j (star row) ∧
        PowerSeries.coeff j (a row) ≤ PowerSeries.coeff j (star row) ∧
        PowerSeries.coeff j (star row) ≤ C*B^j) ∧
      ∀ j, PowerSeries.coeff j (star .genus) ≤ PowerSeries.coeff j (star .descent) := by
  obtain ⟨star,hsys,hunique,hanalytic,hpos,⟨C,B,hC,hB,hbound⟩,hHG⟩ :=
    exact_four_solution _ (fourMajorantBase_bounds b1 b2 b3 b4).1
  have hdom := actual_four_domination a star ha ha0 b1 b2 b3 b4 hb1 hb2 hb3 hb4 hfour hsys
  exact ⟨star,C,B,hC,hB,hsys,hunique,hanalytic,fun row j => ⟨hpos row j,hdom row j,hbound row j⟩,hHG⟩

end WP.V5.PolynomialCertificate.Completion
