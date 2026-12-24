import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ErrorPositivity

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries

lemma error_components_summable (V : PowerSeries ℝ) (b δ r : ℝ) (hV : psPositive V)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hr : 0 ≤ r) (hVs : scalarSummable V r)
    (hbr : b*r < 1) (hδr : δ⁻¹*r < 1) (hQsmall : b*r*(scalarMass V r)^2 < 1) :
    scalarSummable (errorForcing V b δ) r ∧ scalarSummable (errorKernelE V b) r ∧
      scalarSummable (errorKernelH V b) r ∧ scalarSummable (errorKernelG V b) r := by
  have hB := scalarSummable_C b r
  have hBp := psPositive_C b hb
  have hT := formalExp_summable b r hb hr hbr
  have hTp := formalExp_positive b hb
  have hV2 := scalarSummable_pow hVs hV hr 2
  have hV2p := psPositive_pow hV 2
  have hV3 := scalarSummable_pow hVs hV hr 3
  have hV3p := psPositive_pow hV 3
  have hBX := scalarSummable_mul hB (scalarSummable_X r) hBp psPositive_X hr
  have hBXp := psPositive_mul hBp psPositive_X
  have hQ := scalarSummable_mul hBX hV2 hBXp hV2p hr
  have hQp := psPositive_mul hBXp hV2p
  have hQm : scalarMass (C b*PowerSeries.X*V^2) r=b*r*(scalarMass V r)^2 := by
    rw [scalarMass_mul hBX hV2 hBXp hV2p hr,scalarMass_mul hB (scalarSummable_X r) hBp psPositive_X hr,
      scalarMass_C,scalarMass_X,scalarMass_pow hVs hV hr]
  have hR := scalarSummable_inverse hQ hQp hr (by simp) (by rw [hQm]; exact hQsmall)
  have hRp := geometric_inverse_nonnegative (C b*PowerSeries.X*V^2) (by simp) hQp
  have hDq := scalarSummable_mul (scalarSummable_C δ⁻¹ r) (scalarSummable_X r)
    (psPositive_C δ⁻¹ (inv_nonneg.mpr hδ.le)) psPositive_X hr
  have hDqp := psPositive_mul (psPositive_C δ⁻¹ (inv_nonneg.mpr hδ.le)) psPositive_X
  have hDm : scalarMass (C δ⁻¹*PowerSeries.X) r=δ⁻¹*r := by
    rw [scalarMass_mul (scalarSummable_C δ⁻¹ r) (scalarSummable_X r)
      (psPositive_C δ⁻¹ (inv_nonneg.mpr hδ.le)) psPositive_X hr,scalarMass_C,scalarMass_X]
  have hD := scalarSummable_inverse hDq hDqp hr (by simp) (by rw [hDm]; exact hδr)
  have hDp := geometric_inverse_nonnegative (C δ⁻¹*PowerSeries.X) (by simp) hDqp
  have hF : scalarSummable (errorForcing V b δ) r := scalarSummable_add
    (scalarSummable_mul (scalarSummable_mul (scalarSummable_mul hB hV3 hBp hV3p hr) hT
      (psPositive_mul hBp hV3p) hTp hr) (scalarSummable_pow hR hRp hr 3)
      (psPositive_mul (psPositive_mul hBp hV3p) hTp) (psPositive_pow hRp 3) hr)
    (scalarSummable_mul hB hD hBp hDp hr)
  have hBT := scalarSummable_mul hB hT hBp hTp hr
  have hBTp := psPositive_mul hBp hTp
  have hE := scalarSummable_mul hBT
    (scalarSummable_add (scalarSummable_mul (scalarSummable_X r) hV2 psPositive_X hV2p hr)
      (source_weighted_loss_summable V b r 2 1 hV hb hr hVs hQsmall)) hBTp
    (psPositive_add (psPositive_mul psPositive_X hV2p) (source_weighted_loss_positive V b 2 1 hV hb)) hr
  have hH := scalarSummable_mul hBT (source_weighted_loss_summable V b r 1 0 hV hb hr hVs hQsmall)
    hBTp (source_weighted_loss_positive V b 1 0 hV hb) hr
  have hTV3 := scalarSummable_mul hT hV3 hTp hV3p hr
  have hT0 : constantCoeff (formalExp b)=1 := by simp [formalExp]
  have hGtail := scalarSummable_sub hTV3 (scalarSummable_C ((constantCoeff V)^3) r)
  have hGtailp : psPositive (formalExp b*V^3-C ((constantCoeff V)^3)) := by
    have hh := remove_constant_positive (formalExp b*V^3) (psPositive_mul hTp hV3p)
    simpa only [map_mul,hT0,one_mul,map_pow] using hh
  have hG := scalarSummable_mul hB hGtail hBp hGtailp hr
  exact ⟨hF,hE,hH,hG⟩

lemma known_error_components_convergent (Cex C B b δ : ℝ) (hCex : 1 ≤ Cex) (hC : 0 < C)
    (hB : 0 < B) (hb : 0 < b) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧
      scalarSummable (errorForcing (knownAndExactMajorant Cex C B) b δ) r ∧
      scalarSummable (errorKernelE (knownAndExactMajorant Cex C B) b) r ∧
      scalarSummable (errorKernelH (knownAndExactMajorant Cex C B) b) r ∧
      scalarSummable (errorKernelG (knownAndExactMajorant Cex C B) b) r := by
  let A := Cex+2*C
  have hA : 0 < A := by dsimp [A]; linarith
  have hR : 0 < min δ (min ((2*B)⁻¹) (min b⁻¹ ((b*A^2)⁻¹))) :=
    lt_min hδ (lt_min (inv_pos.mpr (by positivity)) (lt_min (inv_pos.mpr hb) (inv_pos.mpr (by positivity))))
  obtain ⟨r,hr,hrR⟩ := exists_between hR
  have hrδ : r<δ := (lt_min_iff.mp hrR).1
  have hrB : r<(2*B)⁻¹ := (lt_min_iff.mp (lt_min_iff.mp hrR).2).1
  have hrb : r<b⁻¹ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hrR).2).2).1
  have hrQ : r<(b*A^2)⁻¹ := (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hrR).2).2).2
  have hBr : B*r<1/2 := by
    have hh := mul_lt_mul_of_pos_left hrB (show 0<2*B by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at hh
    linarith
  have hbr : b*r<1 := by simpa only [mul_inv_cancel₀ hb.ne'] using mul_lt_mul_of_pos_left hrb hb
  have hqr : b*r*A^2<1 := by
    have hh := mul_lt_mul_of_pos_left hrQ (show 0<b*A^2 by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at hh
    nlinarith
  have hδr : δ⁻¹*r<1 := by simpa only [inv_mul_cancel₀ hδ.ne'] using mul_lt_mul_of_pos_left hrδ (inv_pos.mpr hδ)
  have hV := knownAndExact_positive Cex C B (by linarith) hC.le hB.le
  have hVs := knownAndExact_summable Cex C B r hB.le hr.le (by linarith)
  have hm0 : 0 ≤ scalarMass (knownAndExactMajorant Cex C B) r :=
    tsum_nonneg fun α => mvWeight_nonneg (axis_positive _ hV) hr.le α
  have hmA := knownAndExact_mass_le Cex C B r hC.le hB.le hr.le hBr.le
  have hsmall : b*r*(scalarMass (knownAndExactMajorant Cex C B) r)^2<1 :=
    (mul_le_mul_of_nonneg_left (sq_le_sq₀ hm0 hA.le |>.2 hmA) (mul_nonneg hb.le hr.le)).trans_lt hqr
  exact ⟨r,hr,error_components_summable _ b δ r hV hb.le hδ hr.le hVs hbr hδr hsmall⟩

end WP.V5.PolynomialRemainder
