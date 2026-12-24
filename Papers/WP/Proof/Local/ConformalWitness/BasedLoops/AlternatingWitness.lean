import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.PairBorel
import Papers.WP.Proof.Local.ConformalWitness.NullTransfer

/-! A literal four-ray signed-chord screen on the SAME actual embedded based
circles, its Borel recognition and exact countable-TV-null transfer. -/

noncomputable section

open Set Topology MeasureTheory ProbabilityTheory Filter
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.BasedLoops

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.Factorial WP.V5.Local.Factorial.ExpectedProof
open WP.V5.Local.ConformalWitness
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration

def radialVector (a : PSL2) : ℂ := klein (a • UpperHalfPlane.I)

theorem continuous_radialVector : Continuous radialVector :=
  continuous_klein.comp (continuous_id.smul continuous_const)

/-- The actual unit direction of the Klein endpoint, when nonzero. The zero
case is excluded explicitly in the ray screen. -/
def radialDirection (a : PSL2) : ℂ := ‖radialVector a‖⁻¹ • radialVector a

theorem measurable_radialDirection : Measurable radialDirection :=
  (continuous_radialVector.measurable.norm.inv).smul continuous_radialVector.measurable

theorem radialDirection_norm {a : PSL2} (hne : radialVector a ≠ 0) :
    ‖radialDirection a‖ = 1 := by
  rw [radialDirection, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)

def complexCross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

theorem continuous_complexCross : Continuous (fun p : ℂ × ℂ => complexCross p.1 p.2) := by
  unfold complexCross
  fun_prop

/-- Strict separation of the two actual B-directions by the chord between
the two actual A-directions on the unit circle. No orientation or handle
classification theorem is assumed through this definition. -/
def alternatingRays (a : Fin 2 → PSL2) : Prop :=
  radialVector (a 0) ≠ 0 ∧ radialVector ((a 0)⁻¹) ≠ 0 ∧
  radialVector (a 1) ≠ 0 ∧ radialVector ((a 1)⁻¹) ≠ 0 ∧
  complexCross (radialDirection ((a 0)⁻¹) - radialDirection (a 0))
      (radialDirection (a 1) - radialDirection (a 0)) *
    complexCross (radialDirection ((a 0)⁻¹) - radialDirection (a 0))
      (radialDirection ((a 1)⁻¹) - radialDirection (a 0)) < 0

theorem measurableSet_alternatingRays : MeasurableSet {a : Fin 2 → PSL2 | alternatingRays a} := by
  have h0 : Measurable (fun a : Fin 2 → PSL2 => radialVector (a 0)) := continuous_radialVector.measurable.comp (measurable_pi_apply (0 : Fin 2))
  have h1 : Measurable (fun a : Fin 2 → PSL2 => radialVector (a 1)) := continuous_radialVector.measurable.comp (measurable_pi_apply (1 : Fin 2))
  have hi0 : Measurable (fun a : Fin 2 → PSL2 => radialVector ((a 0)⁻¹)) := continuous_radialVector.measurable.comp (measurable_pi_apply (0 : Fin 2)).inv
  have hi1 : Measurable (fun a : Fin 2 → PSL2 => radialVector ((a 1)⁻¹)) := continuous_radialVector.measurable.comp (measurable_pi_apply (1 : Fin 2)).inv
  have d0 : Measurable (fun a : Fin 2 → PSL2 => radialDirection (a 0)) := measurable_radialDirection.comp (measurable_pi_apply (0 : Fin 2))
  have d1 : Measurable (fun a : Fin 2 → PSL2 => radialDirection (a 1)) := measurable_radialDirection.comp (measurable_pi_apply (1 : Fin 2))
  have di0 : Measurable (fun a : Fin 2 → PSL2 => radialDirection ((a 0)⁻¹)) := measurable_radialDirection.comp (measurable_pi_apply (0 : Fin 2)).inv
  have di1 : Measurable (fun a : Fin 2 → PSL2 => radialDirection ((a 1)⁻¹)) := measurable_radialDirection.comp (measurable_pi_apply (1 : Fin 2)).inv
  have hc0 := continuous_complexCross.measurable.comp ((di0.sub d0).prodMk (d1.sub d0))
  have hc1 := continuous_complexCross.measurable.comp ((di0.sub d0).prodMk (di1.sub d0))
  exact (measurableSet_eq_fun h0 measurable_const).compl.inter
    ((measurableSet_eq_fun hi0 measurable_const).compl.inter
      ((measurableSet_eq_fun h1 measurable_const).compl.inter
        ((measurableSet_eq_fun hi1 measurable_const).compl.inter
          (measurableSet_lt (hc0.mul hc1) measurable_const))))

/-- The extra finite geometric screen belongs to the SAME pair of actual
original quotient circles, not to another existential witness. -/
def alternatingPair (Gamma : SurfaceGroup) (n : ℕ) : Prop :=
  ∃ a : Fin 2 → PSL2,
    ((∀ i, a i ∈ Gamma.val.group) ∧ rootScreen n (a 0) ∧ rootScreen n (a 1) ∧
      parameterFibers Gamma selfAllowed (a 0) (a 0) ∧
      parameterFibers Gamma selfAllowed (a 1) (a 1) ∧
      parameterFibers Gamma crossAllowed (a 0) (a 1)) ∧ alternatingRays a

def alternatingPairMass (n : ℕ) (q : Configuration PSL2) : ℝ≥0∞ :=
  countingPower q 2 {a | goodPair n q a ∧ alternatingRays a}

theorem measurable_alternatingPairMass (n : ℕ) : Measurable (alternatingPairMass n) :=
  measurable_restrictedPairMass n measurableSet_alternatingRays

theorem alternatingPair_iff_mass (Gamma : SurfaceGroup) (n : ℕ) :
    alternatingPair Gamma n ↔ alternatingPairMass n (actualFullWindow Gamma (2 * n)) ≠ 0 :=
  geometricPairWith_iff_mass Gamma n _ measurableSet_alternatingRays

theorem measurableSet_alternatingPair (n : ℕ) :
    MeasurableSet {Gamma : SurfaceGroup | alternatingPair Gamma n} := by
  have he : {Gamma : SurfaceGroup | alternatingPair Gamma n} =
      {Gamma | alternatingPairMass n (actualFullWindow Gamma (2 * n)) ≠ 0} := by
    ext Gamma
    exact alternatingPair_iff_mass Gamma n
  rw [he]
  exact (measurableSet_eq_fun ((measurable_alternatingPairMass n).comp
    (measurable_actual_full_window (2 * n))) measurable_const).compl

/-- Explicitly retain the genuine standard additive-circle domain. -/
theorem additiveCircle_isEmbedding (Gamma : SurfaceGroup) {a : PSL2}
    (ha : a ∈ Gamma.val.group) (hf : parameterFibers Gamma selfAllowed a a) :
    IsEmbedding (fun z : AddCircle (1 : ℝ) =>
      circleMap Gamma ha (loopCircleHomeomorphAddCircle.symm z)) :=
  ((circleMap_isEmbedding_iff Gamma ha).mpr hf).comp
    loopCircleHomeomorphAddCircle.symm.isEmbedding

theorem alternatingPair_genuine_circles (Gamma : SurfaceGroup) (n : ℕ)
    (h : alternatingPair Gamma n) :
    ∃ a : Fin 2 → PSL2, ∃ ha : ∀ i, a i ∈ Gamma.val.group,
      IsEmbedding (circleMap Gamma (ha 0)) ∧ IsEmbedding (circleMap Gamma (ha 1)) ∧
      (∀ x y : LoopCircle, circleMap Gamma (ha 0) x = circleMap Gamma (ha 1) y →
        x = Quot.mk loopCircleEndpoint 0 ∧ y = Quot.mk loopCircleEndpoint 0) ∧ alternatingRays a := by
  obtain ⟨a, ⟨ha, _, _, hf0, hf1, hfc⟩, hr⟩ := h
  exact ⟨a, ha, (circleMap_isEmbedding_iff Gamma (ha 0)).mpr hf0,
    (circleMap_isEmbedding_iff Gamma (ha 1)).mpr hf1,
    (circle_cross_fibers_iff Gamma (ha 0) (ha 1)).mp hfc, hr⟩

theorem measurableSet_exists_alternatingPair :
    MeasurableSet {Gamma : SurfaceGroup | ∃ n : ℕ, alternatingPair Gamma n} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion measurableSet_alternatingPair

/-- Statistical vanishing is explicit and remains to be proved from actual
carrier bounds. This theorem supplies only the genuine geometric TV transfer
on the original measures, with the existing FULL-window TV convention. -/
theorem alternatingPair_null_of_window_tv
    (mu : Measure SurfaceGroup) (nu : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure mu] [∀ k, IsFiniteMeasure (nu k)]
    (hTV : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((nu k).map (fun Gamma => actualFullWindow Gamma N))
      (mu.map (fun Gamma => actualFullWindow Gamma N))) atTop (𝓝 0))
    (hzero : ∀ n : ℕ, Tendsto (fun k =>
      ((nu k) {Gamma | alternatingPair Gamma n}).toReal) atTop (𝓝 0)) :
    mu {Gamma | ∃ n : ℕ, alternatingPair Gamma n} = 0 := by
  simp only [Set.ofPred_exists]
  apply measure_iUnion_null
  intro n
  let B : Set (Configuration PSL2) := {q | alternatingPairMass n q ≠ 0}
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_alternatingPairMass n) measurable_const).compl
  have he : (fun Gamma => actualFullWindow Gamma (2 * n)) ⁻¹' B =
      {Gamma : SurfaceGroup | alternatingPair Gamma n} := by
    ext Gamma
    exact (alternatingPair_iff_mass Gamma n).symm
  have hz : Tendsto (fun k =>
      (((nu k).map (fun Gamma => actualFullWindow Gamma (2 * n))) B).toReal) atTop (𝓝 0) := by
    simp only [Measure.map_apply (measurable_actual_full_window (2 * n)) hB, he]
    exact hzero n
  have h := null_of_tv_and_vanishing
    (mu.map (fun Gamma => actualFullWindow Gamma (2 * n)))
    (fun k => (nu k).map (fun Gamma => actualFullWindow Gamma (2 * n))) B hB (hTV (2 * n)) hz
  simpa only [Measure.map_apply (measurable_actual_full_window (2 * n)) hB, he] using h

end WP.V5.Local.ConformalWitness.BasedLoops
