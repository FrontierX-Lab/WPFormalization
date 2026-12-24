import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeRotationAction
import Mathlib.Analysis.Fourier.AddCircle

/-! The genuine continuous bridge minimum root is uniform and independent of its rerooted path. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path := C(Time, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def minimumShifted (x : Path) : Path :=
  actualArityBridgeCircularRotation x (actualArityBridgeCircularMinimum x)

private def rootAndPath (x : Path) : Circle × Path :=
  (actualArityBridgeCircularMinimum x, minimumShifted x)

private theorem measurable_minimumShifted : Measurable minimumShifted :=
  continuous_actualArityBridgeCircularRotation.measurable.comp
    (measurable_id.prodMk measurable_actualArityBridgeCircularMinimum)

private theorem measurable_rootAndPath : Measurable rootAndPath :=
  measurable_actualArityBridgeCircularMinimum.prodMk measurable_minimumShifted

private def translateRoot (u : Circle) (p : Circle × Path) : Circle × Path :=
  (p.1 - u, p.2)

private theorem measurable_translateRoot (u : Circle) : Measurable (translateRoot u) :=
  (measurable_fst.sub measurable_const).prodMk measurable_snd

private theorem root_law_translate (u : Circle) :
    ((actualMarkedBridgeWienerLaw 0 : Measure Path).map rootAndPath).map (translateRoot u) =
      (actualMarkedBridgeWienerLaw 0 : Measure Path).map rootAndPath := by
  let μ := (actualMarkedBridgeWienerLaw 0 : Measure Path)
  let θ (x : Path) := actualArityBridgeCircularRotation x u
  have hθ : Continuous θ := continuous_actualArityBridgeCircularRotation.comp
    (continuous_id.prodMk continuous_const)
  have hInv : μ.map θ = μ :=
    congrArg (fun p : ProbabilityMeasure Path => (p : Measure Path))
      (actualMarkedBridgeWienerLaw_cyclic_invariance u)
  have hEq : translateRoot u ∘ rootAndPath =ᵐ[μ] rootAndPath ∘ θ := by
    filter_upwards [actualMarkedBridgeWienerLaw_ae_uniqueArgmin] with x hx
    change (actualArityBridgeCircularMinimum x - u, minimumShifted x) =
      (actualArityBridgeCircularMinimum (θ x), minimumShifted (θ x))
    exact Prod.ext (actualArityBridgeCircularMinimum_rotate x u hx).symm
      (actualArityBridgeAtMinimumRotation_rotate x u hx).symm
  change (μ.map rootAndPath).map (translateRoot u) = μ.map rootAndPath
  rw [Measure.map_map (measurable_translateRoot u) measurable_rootAndPath,
    Measure.map_congr hEq, ← Measure.map_map measurable_rootAndPath hθ.measurable, hInv]

/-- The minimum of the actual centered Wiener bridge has the normalized circle Haar law,
independently of the genuine path shifted to that minimum. -/
theorem actualMarkedBridgeWienerLaw_minimum_and_rotation_product :
    (actualMarkedBridgeWienerLaw 0 : Measure Path).map
      (fun x => (actualArityBridgeCircularMinimum x,
        actualArityBridgeCircularRotation x (actualArityBridgeCircularMinimum x))) =
      (AddCircle.haarAddCircle : Measure Circle).prod
        ((actualMarkedBridgeWienerLaw 0 : Measure Path).map
          (fun x => actualArityBridgeCircularRotation x (actualArityBridgeCircularMinimum x))) := by
  let haar : Measure Circle := AddCircle.haarAddCircle
  let μ := (actualMarkedBridgeWienerLaw 0 : Measure Path)
  let γ := μ.map rootAndPath
  let : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff
    measurable_rootAndPath.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure haar := inferInstanceAs
    (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure Circle))
  have hMarg : γ.map Prod.snd = μ.map minimumShifted := by
    dsimp only [γ]
    rw [Measure.map_map measurable_snd measurable_rootAndPath]
    rfl
  change γ = haar.prod (μ.map minimumShifted)
  rw [← hMarg]
  apply Measure.ext_prod
  intro A B hA hB
  let transport (p : Circle × (Circle × Path)) := (p.2.1 - p.1, p.2.2)
  let E := transport ⁻¹' (A ×ˢ B)
  have hE : MeasurableSet E :=
    (hA.prod hB).preimage ((measurable_snd.fst.sub measurable_fst).prodMk measurable_snd.snd)
  have hFirst : (haar.prod γ) E = γ (A ×ˢ B) := by
    rw [Measure.prod_apply hE]
    have hEval (u : Circle) : γ (Prod.mk u ⁻¹' E) = γ (A ×ˢ B) := by
      change γ ((translateRoot u) ⁻¹' (A ×ˢ B)) = γ (A ×ˢ B)
      rw [← Measure.map_apply (measurable_translateRoot u) (hA.prod hB), root_law_translate]
    simp [hEval]
  have hSecond : (haar.prod γ) E = haar A * (γ.map Prod.snd) B := by
    rw [Measure.prod_apply_symm hE, Measure.map_apply measurable_snd hB]
    have hEval (p : Circle × Path) :
        haar ((fun u => (u, p)) ⁻¹' E) = (Prod.snd ⁻¹' B).indicator (fun _ => haar A) p := by
      by_cases hP : p.2 ∈ B
      · have he : (fun u => (u, p)) ⁻¹' E = (fun u => p.1 - u) ⁻¹' A := by
          ext u
          change (p.1 - u ∈ A ∧ p.2 ∈ B) ↔ p.1 - u ∈ A
          simp [hP]
        rw [he, Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' B from hP)]
        exact (haar.measurePreserving_sub_left p.1).measure_preimage hA.nullMeasurableSet
      · have he : (fun u => (u, p)) ⁻¹' E = ∅ := by
          ext u
          change (p.1 - u ∈ A ∧ p.2 ∈ B) ↔ False
          simp [hP]
        rw [he, measure_empty, Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' B from hP)]
    simp_rw [hEval]
    rw [lintegral_indicator (hB.preimage measurable_snd), lintegral_const,
      Measure.restrict_apply_univ]
  rw [Measure.prod_prod]
  exact hFirst.symm.trans hSecond

/-- An independent Haar angle rotates the actual minimum-rooted path back to the original
centered Wiener bridge law. -/
theorem actualMarkedBridgeWienerLaw_inverse_minimum_rotation :
    ((AddCircle.haarAddCircle : Measure Circle).prod
      ((actualMarkedBridgeWienerLaw 0 : Measure Path).map
        (fun x => actualArityBridgeCircularRotation x (actualArityBridgeCircularMinimum x)))).map
      (fun p => actualArityBridgeCircularRotation p.2 (-p.1)) =
    (actualMarkedBridgeWienerLaw 0 : Measure Path) := by
  let μ := (actualMarkedBridgeWienerLaw 0 : Measure Path)
  let G (p : Circle × Path) := actualArityBridgeCircularRotation p.2 (-p.1)
  have hG : Measurable G := continuous_actualArityBridgeCircularRotation.measurable.comp
    (measurable_snd.prodMk measurable_fst.neg)
  rw [← actualMarkedBridgeWienerLaw_minimum_and_rotation_product]
  change (μ.map rootAndPath).map G = μ
  rw [Measure.map_map hG measurable_rootAndPath]
  have he : G ∘ rootAndPath = fun x => actualArityBridgeCircularRotation x 0 := by
    funext x
    change actualArityBridgeCircularRotation (actualArityBridgeCircularRotation x
      (actualArityBridgeCircularMinimum x)) (-actualArityBridgeCircularMinimum x) = _
    rw [actualArityBridgeCircularRotation_add, add_neg_cancel]
  rw [he]
  exact congrArg (fun p : ProbabilityMeasure Path => (p : Measure Path))
    (actualMarkedBridgeWienerLaw_cyclic_invariance 0)

end WP.V5.Brownian.BC.OrdinaryOffspring
