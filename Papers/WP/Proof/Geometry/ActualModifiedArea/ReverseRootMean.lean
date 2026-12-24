import Papers.WP.Proof.Geometry.ActualModifiedArea.ShortCollarRootDomination
import Papers.WP.Proof.Geometry.ActualModifiedArea.PointedRootAreaBias

/-! Reverse root-law domination at the actual WP endpoint. The error is
the WP mean added area of the real very short collars. This gives a route
to parabolic support of every new-area limit using the known old root law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators Topology

universe u v w z y

namespace WP.V5.Spectral.ModifiedArea

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.AnnularMean WP.V5.Stage1.SphereMean WP.V5.MeasuredGeometry
open WP.V5.Geometry.ConformalNormal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) {n : ℕ} (hs : WP.Stable 0 n)

private theorem short_inverse_sum_eq_actual_simple_sum
    (X : G.Moduli 0 n (fun _ => 0)) (t : ℝ) (ht : t ≤ collarDelta) :
    let C := (W.typeData 0 n hs).sourceCusps X
    (∑ c ∈ (sourceShortClasses C).filter (fun c => Classes.length C.lift.group c ≤ t),
      (Classes.length C.lift.group c)⁻¹) =
      actualSimpleSum (A.model 0 n X) t (fun L => L⁻¹) := by
  intro C
  rw [Finset.sum_filter, sourceShortClasses_weighted_sum W hs X
    (fun L => if L ≤ t then L⁻¹ else 0)]
  unfold actualSimpleSum
  rw [← Finset.sum_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, mem_actualSimpleFamily]
  constructor
  · rintro ⟨⟨_,hS⟩,hL⟩
    exact ⟨hL,hS⟩
  · rintro ⟨hL,hS⟩
    exact ⟨⟨hL.trans ht,hS⟩,hL⟩

private theorem new_root_test_le_old_plus_short_waists
    (t : ℝ) (ht : 0 < t) (htδ : t ≤ collarDelta)
    (F : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → ℝ≥0∞)
    (hF : ∀ X p, F X p ≤ 1) (X : G.Moduli 0 n (fun _ => 0)) :
    newRootTest W hs F X ≤ ENNReal.ofReal (1 + (max 1 (5*collarB/t))^2) *
      oldRootTest W hs F X + ENNReal.ofReal
        ((100*collarB^2) * actualSimpleSum (A.model 0 n X) t (fun L => L⁻¹)) := by
  let C := (W.typeData 0 n hs).sourceCusps X
  let := C.discrete
  let := C.free
  let : MeasurableSpace (FilledWPSphere W hs X) := borel _
  let : BorelSpace (FilledWPSphere W hs X) := ⟨rfl⟩
  let E := Measure.map (oldPoint C.lift.group) (shortWaistAddedMeasure C t)
  change (∫⁻ p, F X p ∂areaMeasure (actualWeight C)) ≤
    ENNReal.ofReal (1 + (max 1 (5*collarB/t))^2) *
      (∫⁻ p, F X p ∂oldFilledMeasure C) + _
  rw [actual_weight_area_eq_modified_measure]
  refine (lintegral_mono' (new_filled_measure_le_old_plus_short_waists C t ht) le_rfl).trans ?_
  rw [lintegral_add_measure,lintegral_smul_measure,smul_eq_mul]
  refine add_le_add le_rfl ?_
  calc
    (∫⁻ p, F X p ∂E) ≤ ∫⁻ _p, (1:ℝ≥0∞) ∂E := lintegral_mono (hF X)
    _ = shortWaistAddedMeasure C t univ := by
      rw [lintegral_const,one_mul]
      exact Measure.map_apply (continuous_oldPoint C.lift.group).measurable MeasurableSet.univ |>.trans
        (by rw [preimage_univ])
    _ ≤ _ := by
      have h := shortWaistAddedMeasure_mass_le C t
      have hSum := short_inverse_sum_eq_actual_simple_sum W hs X t htδ
      dsimp only at hSum
      rwa [hSum] at h

private theorem inverse_mean_area_mul_cusps (M : ℝ≥0∞) (a : ℝ) (ha : 0 < a)
    (n : ℕ) (hn : 0 < n) (hM : ENNReal.ofReal (a*n) ≤ M)
    (r : ℝ) :
    M⁻¹ * ENNReal.ofReal (r*n) ≤ ENNReal.ofReal (r/a) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < a*n := mul_pos ha hnR
  calc
    _ ≤ (ENNReal.ofReal (a*n))⁻¹ * ENNReal.ofReal (r*n) :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hM) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hpos,← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
      congr 1
      field_simp

variable (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

include MI Slices in
/-- The new-area tests are dominated by the same old-area root tests up
to a uniform linear error in the very-short-waist threshold. -/
theorem wp_new_filled_root_test_domination :
    ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0 < t → t ≤ collarDelta →
      ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n)
      (F : ∀ X : G.Moduli 0 n (fun _ => 0), FilledWPSphere W hs X → ℝ≥0∞),
      (∀ X p, F X p ≤ 1) →
      ((∫⁻ X, wpModifiedArea W hs X ∂wpProbability G 0 n)⁻¹ *
        ∫⁻ X, newRootTest W hs F X ∂wpProbability G 0 n) ≤
      ENNReal.ofReal K * ((ENNReal.ofReal (2 * Real.pi * ((n:ℝ)-2)))⁻¹ *
        ∫⁻ X, oldRootTest W hs F X ∂wpProbability G 0 n) + ENNReal.ofReal (E*t) := by
  obtain ⟨D,hD,hMean⟩ := actual_sphere_inverse_waist_bound T MI A hc W Slices 1 (by norm_num)
  let a := capLowerMass
  let B := 100 * collarB^2
  have ha : 0 < a := capLowerMass_positive
  have hB : 0 < B := by dsimp [B]; positivity [collarB_positive]
  refine ⟨B*D/a,by positivity,fun t ht htδ => ?_⟩
  let K := 1 + (max 1 (5*collarB/t))^2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2*Real.pi/a*K,by positivity [Real.pi_pos],fun n hn hs F hF => ?_⟩
  let μ := wpProbability G 0 n
  let : IsProbabilityMeasure μ :=
    WP.V5.CoefficientsVolume.actual_wp_probability P G 0 n hs (by omega)
  let I := ∫⁻ X, oldRootTest W hs F X ∂μ
  let J := ∫⁻ X, newRootTest W hs F X ∂μ
  let M := ∫⁻ X, wpModifiedArea W hs X ∂μ
  let V := ENNReal.ofReal (2*Real.pi*((n:ℝ)-2))
  let Z (X : G.Moduli 0 n (fun _ => 0)) := actualSimpleSum (A.model 0 n X) t (fun L => L⁻¹)
  have hZ0 (X : G.Moduli 0 n (fun _ => 0)) : 0 ≤ Z X := by
    apply Finset.sum_nonneg
    intro c _
    exact inv_nonneg.mpr ((A.model 0 n X).curves.representative c).period_pos.le
  have hZR : t ≤ 1 := htδ.trans (collarDelta_lt_half.le.trans (by norm_num))
  obtain ⟨hZI,hZE⟩ := hMean n hn t ht.le hZR
  have hErrAE : AEMeasurable (fun X => ENNReal.ofReal (B*Z X)) μ :=
    (hZI.const_mul B).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hErrInt : (∫⁻ X, ENNReal.ofReal (B*Z X) ∂μ) ≤ ENNReal.ofReal ((B*D*t)*n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZI.const_mul B)
      (Eventually.of_forall fun X => mul_nonneg hB.le (hZ0 X)), integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_left hZE hB.le using 1 <;> ring
  have hJ : J ≤ ENNReal.ofReal K * I + ENNReal.ofReal ((B*D*t)*n) := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal K * oldRootTest W hs F X + ENNReal.ofReal (B*Z X) ∂μ :=
        lintegral_mono (new_root_test_le_old_plus_short_waists W hs t ht htδ F hF)
      _ = ENNReal.ofReal K * I + ∫⁻ X, ENNReal.ofReal (B*Z X) ∂μ := by
        rw [lintegral_add_right' _ hErrAE, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add le_rfl hErrInt
  have hM : ENNReal.ofReal (a*n) ≤ M := by
    have h := lintegral_mono (μ := μ) (wp_modified_area_lower W hs)
    rw [lintegral_const,measure_univ,mul_one] at h
    exact h
  have hnR : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hV : 0 < 2*Real.pi*((n:ℝ)-2) := mul_pos (by positivity) (by linarith)
  have hVI : I = V*(V⁻¹*I) := by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hV).ne' ENNReal.ofReal_ne_top,
      one_mul]
  have hVratio : M⁻¹ * V ≤ ENNReal.ofReal (2*Real.pi/a) := by
    apply (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)).trans
      (inverse_mean_area_mul_cusps M a ha n (by omega) hM (2*Real.pi))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hErr := inverse_mean_area_mul_cusps M a ha n (by omega) hM (B*D*t)
  change M⁻¹ * J ≤ ENNReal.ofReal (2 * Real.pi / a * K) * (V⁻¹ * I) + _
  calc
    _ ≤ M⁻¹ * (ENNReal.ofReal K * I + ENNReal.ofReal ((B*D*t)*n)) :=
      mul_le_mul' le_rfl hJ
    _ = (M⁻¹*V)*ENNReal.ofReal K*(V⁻¹*I) + M⁻¹*ENNReal.ofReal ((B*D*t)*n) := by
      rw [mul_add]
      nth_rw 1 [hVI]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.pi/a)]
      apply add_le_add
      · exact mul_le_mul' (mul_le_mul' hVratio le_rfl) le_rfl
      · convert hErr using 1 <;> congr 1 <;> ring

end WP.V5.Spectral.ModifiedArea
