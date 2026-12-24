import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorOperators
import Papers.WP.Proof.Analysis.Painleve.GIKM.HalfRayBoundaryCauchy

/-! The Cauchy boundary values assembled on the original matching circle and both exterior rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory PainleveCauchyActual

/-- Angular density and both ordered exterior-ray densities for the actual turning contour. -/
abbrev KapaevTurningDensity := CircleCauchyL2 × CauchyHalfRayL2 × CauchyHalfRayL2

private def kapaevTurningCircleBoundary {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (upper : Bool) (f : KapaevTurningDensity) : CircleCauchyL2 :=
  (if upper then insideCircleCauchyProjection f.1 else outsideCircleCauchyProjection f.1) +
    cauchyFactor⁻¹ •
      (kapaevExteriorCircleOperator ha (ε := 1) (by norm_num) hρ f.2.1 +
        kapaevExteriorCircleOperator ha (ε := -1) (by norm_num) hρ f.2.2)

private def kapaevTurningRayBoundary {a ε δ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hDiff : ε ≠ δ) (upper : Bool)
    (circle : CircleCauchyL2) (own other : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  (if upper then upperHalfRayCauchyProjection own else lowerHalfRayCauchyProjection own) +
    kapaevCircleExteriorOperator ha hε hρ circle +
    cauchyFactor⁻¹ • kapaevExteriorRayCrossOperator ha hε hδ hDiff hρ.le other

/-- The simultaneous Cauchy boundary values use the three original contour components. -/
def kapaevTurningCauchyBoundary {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (upper : Bool)
    (f : KapaevTurningDensity) : KapaevTurningDensity :=
  (kapaevTurningCircleBoundary ha hρ upper f,
    kapaevTurningRayBoundary ha hρ (ε := 1) (δ := -1) (by norm_num) (by norm_num)
      (by norm_num) upper f.1 f.2.1 f.2.2,
    kapaevTurningRayBoundary ha hρ (ε := -1) (δ := 1) (by norm_num) (by norm_num)
      (by norm_num) upper f.1 f.2.2 f.2.1)

private lemma kapaevTurningCircleBoundary_jump {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : KapaevTurningDensity) :
    kapaevTurningCircleBoundary ha hρ true f - kapaevTurningCircleBoundary ha hρ false f = f.1 := by
  simp only [kapaevTurningCircleBoundary, ite_true, ite_false, Bool.false_eq_true,
    add_sub_add_right_eq_sub, inside_sub_outsideCircleCauchyProjection]

private lemma kapaevTurningRayBoundary_jump {a ε δ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hDiff : ε ≠ δ)
    (circle : CircleCauchyL2) (own other : CauchyHalfRayL2) :
    kapaevTurningRayBoundary ha hρ hε hδ hDiff true circle own other -
      kapaevTurningRayBoundary ha hρ hε hδ hDiff false circle own other = own := by
  simp only [kapaevTurningRayBoundary, ite_true, ite_false, Bool.false_eq_true,
    add_sub_add_right_eq_sub, upper_sub_lowerHalfRayCauchyProjection]

/-- The combined actual turning boundary has the original positive Cauchy jump. -/
theorem kapaevTurningCauchyBoundary_jump {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : KapaevTurningDensity) :
    kapaevTurningCauchyBoundary ha hρ true f - kapaevTurningCauchyBoundary ha hρ false f = f := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact kapaevTurningCircleBoundary_jump ha hρ f
  · exact kapaevTurningRayBoundary_jump ha hρ _ _ _ _ _ _
  · exact kapaevTurningRayBoundary_jump ha hρ _ _ _ _ _ _

private lemma kapaevTurningCircleBoundary_sub {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f g : KapaevTurningDensity) :
    kapaevTurningCircleBoundary ha hρ false (f - g) =
      kapaevTurningCircleBoundary ha hρ false f - kapaevTurningCircleBoundary ha hρ false g := by
  simp only [kapaevTurningCircleBoundary, Bool.false_eq_true, ite_false, Prod.fst_sub, Prod.snd_sub,
    outsideCircleCauchyProjection_sub, map_sub, smul_add, smul_sub]
  abel

private lemma kapaevTurningRayBoundary_sub {a ε δ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hDiff : ε ≠ δ)
    (x y : CircleCauchyL2) (f g u v : CauchyHalfRayL2) :
    kapaevTurningRayBoundary ha hρ hε hδ hDiff false (x - y) (f - g) (u - v) =
      kapaevTurningRayBoundary ha hρ hε hδ hDiff false x f u -
        kapaevTurningRayBoundary ha hρ hε hδ hDiff false y g v := by
  simp only [kapaevTurningRayBoundary, Bool.false_eq_true, ite_false,
    lowerHalfRayCauchyProjection_sub, map_sub, smul_sub]
  abel

/-- The lower boundary operation is additive on differences in the original contour densities. -/
theorem kapaevTurningCauchyBoundary_sub {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f g : KapaevTurningDensity) :
    kapaevTurningCauchyBoundary ha hρ false (f - g) =
      kapaevTurningCauchyBoundary ha hρ false f - kapaevTurningCauchyBoundary ha hρ false g := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact kapaevTurningCircleBoundary_sub ha hρ f g
  · exact kapaevTurningRayBoundary_sub ha hρ _ _ _ _ _ _ _ _ _
  · exact kapaevTurningRayBoundary_sub ha hρ _ _ _ _ _ _ _ _ _

/-- A common bound on all three rows, independent of the saddle scale. -/
def kapaevTurningCauchyBound (ρ : ℝ) : ℝ :=
  1 + circleExteriorBound ρ + ‖cauchyFactor⁻¹‖ *
    (2 * exteriorCircleBound ρ + exteriorRayCrossBound 1 (-1) + exteriorRayCrossBound (-1) 1)

private lemma norm_kapaevTurningCircleBoundary_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : KapaevTurningDensity) :
    ‖kapaevTurningCircleBoundary ha hρ false f‖ ≤
      (1 + ‖cauchyFactor⁻¹‖ * (2 * exteriorCircleBound ρ)) * ‖f‖ := by
  let OPos := kapaevExteriorCircleOperator ha (ε := 1) (by norm_num) hρ
  let ONeg := kapaevExteriorCircleOperator ha (ε := -1) (by norm_num) hρ
  have hPos : ‖OPos f.2.1‖ ≤ exteriorCircleBound ρ * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm OPos f.2.1).trans
      (mul_le_mul (norm_kapaevExteriorCircleOperator_le ha (by norm_num) hρ)
        ((norm_fst_le f.2).trans (norm_snd_le f)) (norm_nonneg _) (by positivity))
  have hNeg : ‖ONeg f.2.2‖ ≤ exteriorCircleBound ρ * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm ONeg f.2.2).trans
      (mul_le_mul (norm_kapaevExteriorCircleOperator_le ha (by norm_num) hρ)
        ((norm_snd_le f.2).trans (norm_snd_le f)) (norm_nonneg _) (by positivity))
  change ‖outsideCircleCauchyProjection f.1 + cauchyFactor⁻¹ • (OPos f.2.1 + ONeg f.2.2)‖ ≤ _
  calc
    _ ≤ ‖outsideCircleCauchyProjection f.1‖ + ‖cauchyFactor⁻¹‖ * (‖OPos f.2.1‖ + ‖ONeg f.2.2‖) := by
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (norm_add_le (OPos f.2.1) (ONeg f.2.2)) (norm_nonneg _))
    _ ≤ ‖f‖ + ‖cauchyFactor⁻¹‖ * (exteriorCircleBound ρ * ‖f‖ + exteriorCircleBound ρ * ‖f‖) :=
      add_le_add ((norm_outsideCircleCauchyProjection_le f.1).trans (norm_fst_le f))
        (mul_le_mul_of_nonneg_left (add_le_add hPos hNeg) (norm_nonneg _))
    _ = _ := by ring

private lemma norm_kapaevTurningRayBoundary_le {a ε δ ρ N : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (hDiff : ε ≠ δ)
    (circle : CircleCauchyL2) (own other : CauchyHalfRayL2)
    (hC : ‖circle‖ ≤ N) (hR : ‖own‖ ≤ N) (hO : ‖other‖ ≤ N) :
    ‖kapaevTurningRayBoundary ha hρ hε hδ hDiff false circle own other‖ ≤
      (1 + circleExteriorBound ρ + ‖cauchyFactor⁻¹‖ * exteriorRayCrossBound ε δ) * N := by
  let C := kapaevCircleExteriorOperator ha hε hρ
  let R := kapaevExteriorRayCrossOperator ha hε hδ hDiff hρ.le
  have hCb : ‖C circle‖ ≤ circleExteriorBound ρ * N :=
    (ContinuousLinearMap.le_opNorm C circle).trans
      (mul_le_mul (norm_kapaevCircleExteriorOperator_le ha hε hρ) hC
        (norm_nonneg _) (by positivity))
  have hRb : ‖R other‖ ≤ exteriorRayCrossBound ε δ * N :=
    (ContinuousLinearMap.le_opNorm R other).trans
      (mul_le_mul (norm_kapaevExteriorRayCrossOperator_le ha hε hδ hDiff hρ.le) hO
        (norm_nonneg _) (by positivity))
  change ‖lowerHalfRayCauchyProjection own + C circle + cauchyFactor⁻¹ • R other‖ ≤ _
  calc
    _ ≤ ‖lowerHalfRayCauchyProjection own‖ + ‖C circle‖ + ‖cauchyFactor⁻¹‖ * ‖R other‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      exact add_le_add (norm_add_le (lowerHalfRayCauchyProjection own) (C circle)) le_rfl
    _ ≤ N + circleExteriorBound ρ * N + ‖cauchyFactor⁻¹‖ * (exteriorRayCrossBound ε δ * N) :=
      add_le_add (add_le_add ((norm_lowerHalfRayCauchyProjection_le own).trans hR) hCb)
        (mul_le_mul_of_nonneg_left hRb (norm_nonneg _))
    _ = _ := by ring

/-- The combined lower boundary operator is bounded uniformly in the physical saddle scale. -/
theorem norm_kapaevTurningCauchyBoundary_lower_le {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (f : KapaevTurningDensity) :
    ‖kapaevTurningCauchyBoundary ha hρ false f‖ ≤ kapaevTurningCauchyBound ρ * ‖f‖ := by
  have hC := norm_fst_le f
  have hPos := (norm_fst_le f.2).trans (norm_snd_le f)
  have hNeg := (norm_snd_le f.2).trans (norm_snd_le f)
  have hC₀ : 0 ≤ circleExteriorBound ρ := by positivity
  have hE₀ : 0 ≤ exteriorCircleBound ρ := by positivity
  have hP₀ : 0 ≤ exteriorRayCrossBound (1 : ℝ) (-1) := by positivity
  have hN₀ : 0 ≤ exteriorRayCrossBound (-1 : ℝ) 1 := by positivity
  have hB₀ := norm_nonneg (cauchyFactor⁻¹)
  have hP := norm_kapaevTurningRayBoundary_le ha hρ (ε := 1) (δ := -1) (by norm_num) (by norm_num)
    (by norm_num) f.1 f.2.1 f.2.2 hC hPos hNeg
  have hN := norm_kapaevTurningRayBoundary_le ha hρ (ε := -1) (δ := 1) (by norm_num) (by norm_num)
    (by norm_num) f.1 f.2.2 f.2.1 hC hNeg hPos
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · apply (norm_kapaevTurningCircleBoundary_le ha hρ f).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
    dsimp only [kapaevTurningCauchyBound]
    nlinarith only [hC₀, mul_nonneg hB₀ hP₀, mul_nonneg hB₀ hN₀]
  · apply hP.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
    dsimp only [kapaevTurningCauchyBound]
    nlinarith only [mul_nonneg hB₀ hE₀, mul_nonneg hB₀ hN₀]
  · apply hN.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
    dsimp only [kapaevTurningCauchyBound]
    nlinarith only [mul_nonneg hB₀ hE₀, mul_nonneg hB₀ hP₀]

end WP.Analysis.PainleveKapaevSaddleActual
