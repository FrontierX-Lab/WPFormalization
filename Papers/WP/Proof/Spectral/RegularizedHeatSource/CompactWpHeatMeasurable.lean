import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactWpHeatL1
import Papers.WP.Proof.RandomGeometry.CurveLengthMeasures
import Papers.WP.Proof.Probability.PointMeasureCountReconstruction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Measurability of the compact source heat statistic from the measurable
length-prefix counts. The test retains all repetitions on each surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Spectral SimpleHeat
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB)

private theorem primitiveLengthMeasure_measurable {g n : ℕ} :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => primitiveLengthMeasure H X 1) := by
  apply WP.Probability.CountReconstruction.measurable_measure_of_generating_cover (S := range (Iic : ℝ → Set ℝ))
    (W := fun n : ℕ => Iic (n : ℝ))
  · rw [BorelSpace.measurable_eq (α := ℝ),borel_eq_generateFrom_Iic]
  · exact isPiSystem_Iic
  · exact fun n => ⟨(n : ℝ),rfl⟩
  · ext x
    simpa only [mem_iUnion,mem_Iic,mem_univ,iff_true] using exists_nat_ge x
  · intro X n
    rw [primitiveLengthMeasure_Iic H X 1 zero_lt_one]
    exact ENNReal.natCast_lt_top _
  · rintro _ ⟨b,rfl⟩
    exact primitiveLengthMeasure_prefix_measurable H 1 zero_lt_one b

private def repetitionTest (f : ℝ → ℝ) (T ℓ : ℝ) : ℝ :=
  (Iic T).indicator (fun ℓ => ∑ ν ∈ Finset.Icc 1 ⌊T / ℓ⌋₊,
    ℓ * f ((ν : ℝ) * ℓ) / Real.sinh ((ν : ℝ) * ℓ / 2)) ℓ

private theorem repetitionTest_measurable (f : ℝ → ℝ) (hf : Measurable f) (T : ℝ) :
    Measurable (repetitionTest f T) := by
  classical
  let q (ν : ℕ) (ℓ : ℝ) := ℓ * f ((ν : ℝ) * ℓ) / Real.sinh ((ν : ℝ) * ℓ / 2)
  let F (ℓ : ℝ) := ⌊T / ℓ⌋₊
  have hF : Measurable F := (measurable_const.div measurable_id).nat_floor
  have hq (ν : ℕ) : Measurable (q ν) := by
    have hm : Measurable (fun ℓ : ℝ => (ν : ℝ) * ℓ) := measurable_const.mul measurable_id
    exact (measurable_id.mul (hf.comp hm)).div
      (Real.continuous_sinh.measurable.comp (hm.div_const 2))
  have he (ℓ : ℝ) : (∑ ν ∈ Finset.Icc 1 (F ℓ),q ν ℓ) =
      ∑' ν : ℕ, ({ℓ : ℝ | ν ∈ Finset.Icc 1 (F ℓ)}).indicator (q ν) ℓ := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (F ℓ))]
    · apply Finset.sum_congr rfl
      intro ν hν
      exact (Set.indicator_of_mem
        (show ℓ ∈ {y : ℝ | ν ∈ Finset.Icc 1 (F y)} from hν) (q ν)).symm
    · intro ν hν
      exact Set.indicator_of_notMem
        (show ℓ ∉ {y : ℝ | ν ∈ Finset.Icc 1 (F y)} from hν) (q ν)
  unfold repetitionTest
  apply Measurable.indicator _ measurableSet_Iic
  change Measurable (fun ℓ => ∑ ν ∈ Finset.Icc 1 (F ℓ),q ν ℓ)
  simp_rw [he]
  apply Measurable.tsum
  intro ν
  exact (hq ν).indicator (hF (Set.to_countable {N : ℕ | ν ∈ Finset.Icc 1 N}).measurableSet)

/-- Every Borel compact length test in the original primitive statistic is
measurable on the same WP moduli space, at every fixed genus and cusp count. -/
theorem huang_primitive_orbital_measurable {g n : ℕ} (f : ℝ → ℝ) (hf : Measurable f) (T : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => huangPrimitiveOrbital H X f T) := by
  classical
  let κ : ProbabilityTheory.Kernel (G.Moduli g n (fun _ => 0)) ℝ :=
    ⟨fun X => primitiveLengthMeasure H X 1, primitiveLengthMeasure_measurable (H:=H)⟩
  have hm := ((repetitionTest_measurable f hf T).stronglyMeasurable.integral_kernel
    (κ:=κ)).measurable
  convert hm using 1
  funext X
  change huangPrimitiveOrbital H X f T = ∫ ℓ, repetitionTest f T ℓ ∂primitiveLengthMeasure H X 1
  let : Countable (H.Primitive g n X) := by
    apply Set.countable_univ_iff.mp
    have hcover : (⋃ b : ℕ, (H.shortPrimitive X (b : ℝ) : Set (H.Primitive g n X))) = univ := by
      apply eq_univ_of_forall
      intro γ
      obtain ⟨b,hb⟩ := exists_nat_ge (H.length γ)
      exact mem_iUnion.mpr ⟨b,(H.mem_shortPrimitive X b γ).mpr hb⟩
    rw [←hcover]
    exact Set.countable_iUnion (fun b => (H.shortPrimitive X (b : ℝ)).finite_toSet.countable)
  unfold primitiveLengthMeasure curveLengthMeasure
  have hint : (∫ ℓ, repetitionTest f T ℓ ∂Measure.sum (fun γ : {γ : H.Primitive g n X // True} =>
      Measure.dirac (1 * H.length γ.val))) =
      ∑' γ : {γ : H.Primitive g n X // True}, repetitionTest f T (1 * H.length γ.val) := by
    simpa only [one_smul,ENNReal.toReal_one] using
      (integral_sum_dirac (f:=repetitionTest f T)
        (x:=fun γ : {γ : H.Primitive g n X // True} => 1 * H.length γ.val)
        (c:=fun _ => 1) (fun _ => ENNReal.one_ne_top))
  rw [hint]
  let e : H.Primitive g n X ≃ {γ : H.Primitive g n X // True} :=
    { toFun := fun γ => ⟨γ,trivial⟩, invFun := Subtype.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [←e.tsum_eq]
  simp only [e,Equiv.coe_fn_mk,one_mul]
  rw [tsum_eq_sum (s:=H.shortPrimitive X T)]
  · unfold huangPrimitiveOrbital
    apply Finset.sum_congr rfl
    intro γ hγ
    have hh := (H.mem_shortPrimitive X T γ).mp hγ
    simp only [repetitionTest,Set.indicator_of_mem (show H.length γ ∈ Iic T from hh)]
  · intro γ hγ
    have hh : H.length γ ∉ Iic T := fun hh => hγ ((H.mem_shortPrimitive X T γ).mpr hh)
    simp only [repetitionTest,Set.indicator_of_notMem hh]

/-- The finite native heat sum on moduli is Borel, with its actual real and
imaginary components from the same fixed-source length catalogue. -/
theorem actual_wp_compact_heat_orbital_measurable (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ} (R : ℝ) (hR : 2 ≤ R) (z : ℂ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpCompactHeatOrbital W X R hR z) := by
  classical
  by_cases hs : WP.Stable g n
  · have hm₁ := huang_primitive_orbital_measurable (H:=H) (heatCutoffTestRe R hR z)
      (heatCutoffTestRe_contDiff R hR z).continuous.measurable (R+1) (g:=g) (n:=n)
    have hm₂ := huang_primitive_orbital_measurable (H:=H) (heatCutoffTestIm R hR z)
      (heatCutoffTestIm_contDiff R hR z).continuous.measurable (R+1) (g:=g) (n:=n)
    have hm := (Complex.continuous_ofReal.measurable.comp hm₁).add
      ((Complex.continuous_ofReal.measurable.comp hm₂).mul_const Complex.I)
    convert hm using 1
    funext X
    let l := sourceLift W g n hs X
    have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
    have hh := actual_compact_heat_orbital_components A T AC X l hf (R+1) (heatCutoff R hR) z
    rw [actualWpCompactHeatOrbital,dite_eq_left hs]
    change actualCompactHeatOrbital l.group hf (R+1) (heatCutoff R hR) z =
      (huangPrimitiveOrbital H X (heatCutoffTestRe R hR z) (R+1):ℂ) +
        (huangPrimitiveOrbital H X (heatCutoffTestIm R hR z) (R+1):ℂ)*Complex.I
    unfold heatCutoffTestRe heatCutoffTestIm
    rw [←hh.1,←hh.2]
    exact (Complex.re_add_im _).symm
  · simpa only [actualWpCompactHeatOrbital,dite_eq_right hs] using
      (measurable_const (a:= (0:ℂ)) : Measurable (fun _ : G.Moduli g n (fun _ => 0) => (0:ℂ)))

end WP.V5.Stage1.RegularizedHeat
