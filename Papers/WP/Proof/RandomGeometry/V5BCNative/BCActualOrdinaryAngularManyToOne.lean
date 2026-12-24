import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalFiniteLabelIdentification
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootJointLaw
import Mathlib.MeasureTheory.Integral.Pi

/-! The finite original ordinary tree's exact independent-ancestry
identity retains the entire marked angular block, including its signed
physical label and its correlations with the retained offspring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot CutRootComparison WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

private def markedRootAngle (p : PatchShape) (i : BlackOffspringPort p) (x : Coordinates p.shape) :
    BlackMutantRootSeed := ⟨p, x, i⟩

private theorem measurable_markedRootAngle (p : PatchShape) (j : BlackOffspringPort p) :
    Measurable (markedRootAngle p j) :=
  (WP.V5.BC.measurable_sigma_inclusion p).comp (measurable_id.prodMk measurable_const)

private def angularWeightedChildren (f : BlackMutantRootSeed → ℝ≥0∞) (g : FiniteTree → ℝ≥0∞)
    (r : OrdinaryRootForest) : ℝ≥0∞ :=
  ∑ j : OrdinaryRootBlackSlot r.1.1 r.1.2, f (actualOrdinaryMarkedPhysicalChild r j) * g (r.2.2 j)

private theorem measurable_angularWeightedChildren {f : BlackMutantRootSeed → ℝ≥0∞}
    {g : FiniteTree → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (angularWeightedChildren f g) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  let P := ordinaryRootTagPatch p
  let J := OrdinaryRootBlackSlot p.1 p.2
  change Measurable (fun z : Coordinates P.shape × (J → FiniteTree) =>
    ∑ j : J, f (markedRootAngle P (ordinaryRootOutgoingBlackPortEquiv p j) z.1) * g (z.2 j))
  exact Finset.measurable_sum _ fun j _ =>
    ((hf.comp (measurable_markedRootAngle P _)).comp measurable_fst).mul
      (hg.comp ((measurable_pi_apply j).comp measurable_snd))

/-- Sum the product of the original joint marked angular weights along
every actual finite ancestry at the specified ordinary generation. -/
def actualOrdinaryAngularGenerationWeight (f : BlackMutantRootSeed → ℝ≥0∞) :
    ℕ → FiniteTree → ℝ≥0∞
  | 0, _ => 1
  | h + 1, t => angularWeightedChildren f (actualOrdinaryAngularGenerationWeight f h)
      (ordinaryRootReadout t)

theorem measurable_actualOrdinaryAngularGenerationWeight {f : BlackMutantRootSeed → ℝ≥0∞}
    (hf : Measurable f) (h : ℕ) :
    Measurable (actualOrdinaryAngularGenerationWeight f h) := by
  induction h with
  | zero => exact measurable_const
  | succ h ih =>
      exact (measurable_angularWeightedChildren hf ih).comp measurable_ordinaryRootReadout

private def angularMarkedPatchMass (f : BlackMutantRootSeed → ℝ≥0∞) (p : PatchShape) : ℝ≥0∞ :=
  ∑ j : BlackOffspringPort p,
    ∫⁻ x, f (markedRootAngle p j x) ∂patchWeight p • patchCellMeasure p

private theorem angularWeightedChildren_root_integral (p : OrdinaryRootTag)
    {f : BlackMutantRootSeed → ℝ≥0∞} {g : FiniteTree → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ r, angularWeightedChildren f g r ∂ordinaryRootJointComponent p) =
      angularMarkedPatchMass f (ordinaryRootTagPatch p) *
        ∫⁻ t, g t ∂criticalTreeMeasure (Real.pi / 2) := by
  classical
  let μ := criticalTreeMeasure (Real.pi / 2)
  let P := ordinaryRootTagPatch p
  let M := patchWeight P • patchCellMeasure P
  let J := OrdinaryRootBlackSlot p.1 p.2
  let ν := Measure.pi fun _ : J => μ
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  let : IsProbabilityMeasure ν := inferInstance
  let a (j : J) (x : Coordinates P.shape) :=
    f (markedRootAngle P (ordinaryRootOutgoingBlackPortEquiv p j) x)
  let b (j : J) (y : J → FiniteTree) := g (y j)
  have ha (j : J) : Measurable (a j) := hf.comp (measurable_markedRootAngle P _)
  have hb (j : J) : Measurable (b j) := hg.comp (measurable_pi_apply j)
  have hbI (j : J) : (∫⁻ y, b j y ∂ν) = ∫⁻ t, g t ∂μ := by
    have hEval : ν.map (fun y : J → FiniteTree => y j) = μ :=
      (measurePreserving_eval (fun _ : J => μ) j).map_eq
    rw [← hEval, lintegral_map hg (measurable_pi_apply j)]
  have hterm (j : J) :
      Measurable (fun z : Coordinates P.shape × (J → FiniteTree) => a j z.1 * b j z.2) :=
    ((ha j).comp measurable_fst).mul ((hb j).comp measurable_snd)
  have hProd (j : J) :
      (∫⁻ z : Coordinates P.shape × (J → FiniteTree), a j z.1 * b j z.2 ∂M.prod ν) =
        (∫⁻ x, a j x ∂M) * (∫⁻ t, g t ∂μ) := by
    rw [lintegral_prod _ (hterm j).aemeasurable]
    simp_rw [lintegral_const_mul _ (hb j), hbI]
    exact lintegral_mul_const _ (ha j)
  change (∫⁻ r, angularWeightedChildren f g r ∂(M.prod ν).map (Sigma.mk p)) = _
  rw [lintegral_map (measurable_angularWeightedChildren hf hg)
    (WP.V5.BC.measurable_sigma_inclusion p)]
  change (∫⁻ z : Coordinates P.shape × (J → FiniteTree),
    ∑ j : J, a j z.1 * b j z.2 ∂M.prod ν) = _
  rw [lintegral_finsetSum _ (fun j _ => hterm j)]
  simp_rw [hProd]
  rw [← Finset.sum_mul]
  congr 1
  exact (ordinaryRootOutgoingBlackPortEquiv p).sum_comp
    (fun j => ∫⁻ x, f (markedRootAngle P j x) ∂M)

private theorem angularMarkedPatchMass_integral_cell {f : BlackMutantRootSeed → ℝ≥0∞}
    (hf : Measurable f) (p : PatchShape) :
    (∫⁻ d, f d ∂patchWeight p • ((patchCellMeasure p).prod Measure.count).map (Sigma.mk p)) =
      angularMarkedPatchMass f p := by
  let M := patchCellMeasure p
  let F (x : Coordinates p.shape) (j : BlackOffspringPort p) := f ⟨p, x, j⟩
  have hF (x : Coordinates p.shape) : Measurable (F x) := measurable_of_countable _
  have hG : Measurable (fun r : Coordinates p.shape × BlackOffspringPort p => f ⟨p, r⟩) :=
    hf.comp (WP.V5.BC.measurable_sigma_inclusion p)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hf (WP.V5.BC.measurable_sigma_inclusion p)]
  change patchWeight p * (∫⁻ z : Coordinates p.shape × BlackOffspringPort p,
    F z.1 z.2 ∂M.prod Measure.count) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have hCount (x : Coordinates p.shape) :
      (∫⁻ j, F x j ∂Measure.count) = ∑ j : BlackOffspringPort p, F x j := by
    rw [lintegral_count' (hF x), tsum_fintype]
  rw [show (fun x : Coordinates p.shape => ∫⁻ j, F x j ∂Measure.count) =
    (fun x => ∑ j : BlackOffspringPort p, F x j) from funext hCount]
  have hm (j : BlackOffspringPort p) : Measurable (fun x => F x j) :=
    hf.comp (measurable_markedRootAngle p j)
  rw [lintegral_finsetSum _ (fun j _ => hm j), Finset.mul_sum]
  unfold angularMarkedPatchMass
  simp only [lintegral_smul_measure, smul_eq_mul]
  rfl

private theorem angularMarkedPatchMass_sum {f : BlackMutantRootSeed → ℝ≥0∞} (hf : Measurable f) :
    (∑' p : OrdinaryRootTag, angularMarkedPatchMass f (ordinaryRootTagPatch p)) =
      ∫⁻ d, f d ∂blackMutantRootMeasure := by
  classical
  rw [blackMutantRootMeasure, lintegral_sum_measure]
  let S : Set PatchShape := {p | ¬ RootPortRed p}
  have hAt (p : PatchShape) :
      (∫⁻ d, f d ∂if RootPortRed p then 0 else patchWeight p •
        ((patchCellMeasure p).prod Measure.count).map (Sigma.mk p)) =
      S.indicator (angularMarkedPatchMass f) p := by
    by_cases hp : RootPortRed p
    · simp [hp, S]
    · simpa only [hp, ite_false, Set.indicator_of_mem (show p ∈ S from hp)] using
        angularMarkedPatchMass_integral_cell hf p
  simp_rw [hAt]
  rw [← tsum_subtype S]
  exact ordinaryRootNonRedPatchEquiv.tsum_eq
    (fun p : {p : PatchShape // ¬ RootPortRed p} => angularMarkedPatchMass f p.val)

/-- The exact original finite generation moment holds for every
measurable weight of the full marked angular block. In particular it
allows joint dependence on physical label, length, degree and red mark. -/
theorem actualOrdinaryAngularGenerationWeight_integral
    {f : BlackMutantRootSeed → ℝ≥0∞} (hf : Measurable f) (h : ℕ) :
    (∫⁻ t, actualOrdinaryAngularGenerationWeight f h t ∂criticalTreeMeasure (Real.pi / 2)) =
      (∫⁻ d, f d ∂blackMutantRootMeasure)^h := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  induction h with
  | zero => simp [actualOrdinaryAngularGenerationWeight]
  | succ h ih =>
    let g := actualOrdinaryAngularGenerationWeight f h
    have hg := measurable_actualOrdinaryAngularGenerationWeight hf h
    change (∫⁻ t, angularWeightedChildren f g (ordinaryRootReadout t) ∂μ) = _
    rw [← lintegral_map (measurable_angularWeightedChildren hf hg)
      measurable_ordinaryRootReadout, ordinaryCriticalHalf_map_rootReadout, lintegral_sum_measure]
    simp_rw [angularWeightedChildren_root_integral _ hf hg, ih]
    rw [ENNReal.tsum_mul_right, angularMarkedPatchMass_sum hf, pow_succ]
    exact mul_comm _ _

end WP.V5.Brownian.BC.OrdinaryOffspring
