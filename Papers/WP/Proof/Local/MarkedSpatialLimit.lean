import Papers.WP.Proof.Local.MarkedSpatialGood

/-! Integrating the uniform estimate over the original marked words. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology Function

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common OrdinarySpatialCylinder

abbrev Word := List (ℕ × ℕ)

def fiber (w : Word) : Set FiniteTree := {t | ordinaryMarkedWordReadout t = w}

theorem measurable_fiber (w : Word) : MeasurableSet (fiber w) :=
  measurable_ordinaryMarkedWordReadout (measurableSet_singleton _)

theorem sum_fibers (μ : Measure FiniteTree) [IsProbabilityMeasure μ]
    (A : Set Word) (F : FiniteTree → ℂ)
    (hF : IntegrableOn F (ordinaryMarkedWordReadout ⁻¹' A) μ)
    (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ w ∈ A, ‖∫ t in fiber w, F t ∂μ‖ ≤ μ.real (fiber w) * a) :
    ‖∫ t in ordinaryMarkedWordReadout ⁻¹' A, F t ∂μ‖ ≤ a := by
  let E (w : A) := fiber w.val
  have hm (w : A) : MeasurableSet (E w) := measurable_fiber _
  have hd : Pairwise (Disjoint on E) := by
    intro i j h
    exact Set.disjoint_left.mpr fun t ht ht' =>
      h (Subtype.ext ((show ordinaryMarkedWordReadout t = i from ht).symm.trans ht'))
  have he : ordinaryMarkedWordReadout ⁻¹' A = ⋃ w, E w := by
    ext t
    exact ⟨fun h => mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
      obtain ⟨w,hw⟩ := mem_iUnion.mp h
      change ordinaryMarkedWordReadout t ∈ A
      exact (show ordinaryMarkedWordReadout t = w.val from hw).symm ▸ w.property⟩
  rw [he] at hF ⊢
  have hh := hasSum_integral_iUnion hm hd
    ((integrable_const (μ := μ) a).integrableOn (s := ⋃ w, E w))
  refine ((hasSum_integral_iUnion hm hd hF).norm_le_of_bounded hh ?_).trans ?_
  · intro w
    rw [setIntegral_const,smul_eq_mul]
    exact hw w w.property
  · rw [setIntegral_const,smul_eq_mul]
    apply mul_le_of_le_one_left ha
    simp

variable {J : Type} [Fintype J]

def phaseDiff (b : J → ℝ) (p : J → List ℕ) (t : FiniteTree) : ℂ :=
  Complex.exp (Complex.I * (pathLinearCombination b p t : ℂ)) -
    (Real.exp (-(quadratic b (sharedKernel p) / 2)) : ℂ)

theorem phaseInt (b : J → ℝ) (p : J → List ℕ) (μ : Measure FiniteTree)
    [IsFiniteMeasure μ] :
    Integrable (fun t => Complex.exp (Complex.I * (pathLinearCombination b p t : ℂ))) μ := by
  have h : Measurable (pathLinearCombination b p) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      (measurable_ordinarySpatialRankLabel (p j))
  refine Integrable.of_bound (C := 1) (by fun_prop) ?_
  filter_upwards with t
  rw [Complex.norm_exp]
  simp

theorem integral_phaseDiff (N : ℕ) (hN : 0 < N) (s : MarkedSpatialShape)
    (b : J → ℝ) (p : J → List ℕ) (z : ℂ) :
    (∫ t in fiber s.code, z * phaseDiff b p t ∂ChildLaw.conditionedChild N) =
      z * ((ChildLaw.conditionedChild N).real (fiber s.code) •
        (s.mean (markedPathTest b p) [] -
          (Real.exp (-(quadratic b (sharedKernel p) / 2)) : ℂ))) := by
  let := ChildLaw.conditionedChild_probability N hN
  unfold phaseDiff fiber
  rw [integral_const_mul,integral_sub (phaseInt b p _) (integrable_const _),
    s.characteristic_integral,setIntegral_const,smul_sub]

theorem integrate_projection (N : ℕ) (hN : 0 < N) (A : Set Word)
    (b : Word → J → ℝ) (p : Word → J → List ℕ) (z : Word → ℂ)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ w ∈ A, ∃ s : MarkedSpatialShape, s.code = w ∧ ‖z w‖ ≤ 1 ∧
      ‖s.mean (markedPathTest (b w) (p w)) [] -
        (Real.exp (-(quadratic (b w) (sharedKernel (p w)) / 2)) : ℂ)‖ ≤ a)
    (hF : IntegrableOn (fun t => let w := ordinaryMarkedWordReadout t;
                                 z w * phaseDiff (b w) (p w) t)
      (ordinaryMarkedWordReadout ⁻¹' A) (ChildLaw.conditionedChild N)) :
    ‖∫ t in ordinaryMarkedWordReadout ⁻¹' A, (let w := ordinaryMarkedWordReadout t;
      z w * phaseDiff (b w) (p w) t) ∂ChildLaw.conditionedChild N‖ ≤ a := by
  let := ChildLaw.conditionedChild_probability N hN
  apply sum_fibers _ _ _ hF a ha
  intro w hw
  obtain ⟨s,rfl,hz,hs⟩ := h w hw
  have hh : (fun t => let v := ordinaryMarkedWordReadout t;
                       z v * phaseDiff (b v) (p v) t) =ᵐ[
      (ChildLaw.conditionedChild N).restrict (fiber s.code)]
      fun t => z s.code * phaseDiff (b s.code) (p s.code) t := by
    filter_upwards [ae_restrict_mem (measurable_fiber s.code)] with t ht
    dsimp only
    rw [show ordinaryMarkedWordReadout t = s.code from ht]
  rw [integral_congr_ae hh,integral_phaseDiff N hN,norm_mul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg]
  exact (mul_le_of_le_one_left (by positivity) hz).trans
    (mul_le_mul_of_nonneg_left hs measureReal_nonneg)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
