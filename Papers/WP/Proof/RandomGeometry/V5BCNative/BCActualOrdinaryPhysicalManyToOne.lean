import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalChildAddress
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootJointLaw
import Mathlib.MeasureTheory.Integral.Pi

/-! A weighted count of all original finite ordinary ancestry paths has the
exact product expectation of the original one-step black-edge weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

private def ordinaryPhysicalChildWeight (f : ℕ → ℝ≥0∞) (p : OrdinaryRootTag)
    (j : OrdinaryRootBlackSlot p.1 p.2) : ℝ≥0∞ :=
  f (nodeAddress p.1 (embedLeafNode p.1 j.val)).length

private def ordinaryPhysicalWeightedChildren (f : ℕ → ℝ≥0∞) (g : FiniteTree → ℝ≥0∞)
    (r : OrdinaryRootForest) : ℝ≥0∞ :=
  ∑ j : OrdinaryRootBlackSlot r.1.1 r.1.2, ordinaryPhysicalChildWeight f r.1 j * g (r.2.2 j)

private theorem measurable_ordinaryPhysicalWeightedChildren (f : ℕ → ℝ≥0∞)
    {g : FiniteTree → ℝ≥0∞} (hg : Measurable g) :
    Measurable (ordinaryPhysicalWeightedChildren f g) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun z : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) =>
    ∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinaryPhysicalChildWeight f p j * g (z.2 j))
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul
    (hg.comp ((measurable_pi_apply j).comp measurable_snd))

/-- Sum the product of the actual binary black-edge weights along all
ordinary ancestral paths at the indicated generation. -/
def actualOrdinaryPhysicalGenerationWeight (f : ℕ → ℝ≥0∞) : ℕ → FiniteTree → ℝ≥0∞
  | 0, _ => 1
  | h + 1, t => ordinaryPhysicalWeightedChildren f (actualOrdinaryPhysicalGenerationWeight f h)
      (ordinaryRootReadout t)

theorem measurable_actualOrdinaryPhysicalGenerationWeight (f : ℕ → ℝ≥0∞) (h : ℕ) :
    Measurable (actualOrdinaryPhysicalGenerationWeight f h) := by
  induction h with
  | zero => exact measurable_const
  | succ h ih =>
    exact (measurable_ordinaryPhysicalWeightedChildren f ih).comp measurable_ordinaryRootReadout

/-- The total weight of the original complete root patches and all their
actual marked children. Shape, red port, and physical address are retained. -/
def actualOrdinaryPhysicalOneStepMass (f : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : OrdinaryRootTag,
    (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
      ∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinaryPhysicalChildWeight f p j

private theorem ordinaryPhysicalWeightedChildren_component_integral (p : OrdinaryRootTag)
    (f : ℕ → ℝ≥0∞) {g : FiniteTree → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, ordinaryPhysicalWeightedChildren f g r ∂ordinaryRootJointComponent p) =
      (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
        (∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinaryPhysicalChildWeight f p j) *
          ∫⁻ t, g t ∂criticalTreeMeasure (Real.pi / 2) := by
  classical
  let μ := criticalTreeMeasure (Real.pi / 2)
  let z := ordinaryRootTagPatch p
  let M := patchWeight z • patchCellMeasure z
  let J := OrdinaryRootBlackSlot p.1 p.2
  let ν := Measure.pi fun _ : J => μ
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  have hν : IsProbabilityMeasure ν := inferInstance
  have hInt (j : J) : (∫⁻ r : Coordinates z.shape × (J → FiniteTree), g (r.2 j) ∂M.prod ν) =
      M univ * ∫⁻ t, g t ∂μ := by
    have hj : Measurable (fun c : J → FiniteTree => c j) := measurable_pi_apply j
    change (∫⁻ r, (g ∘ (fun c : J → FiniteTree => c j)) r.2 ∂M.prod ν) = _
    rw [← lintegral_map (hg.comp hj) measurable_snd,Measure.map_snd_prod,
      lintegral_smul_measure]
    have he : (∫⁻ c, (g ∘ (fun c : J → FiniteTree => c j)) c ∂ν) = ∫⁻ t, g t ∂μ := by
      have hjν : ν.map (fun c : J → FiniteTree => c j) = μ :=
        (measurePreserving_eval (fun _ : J => μ) j).map_eq
      rw [← hjν]
      exact (lintegral_map (μ := ν) hg hj).symm
    rw [he]
    rfl
  have hM : M univ = patchWeight z * patchAngularVolume z := by
    rw [Measure.smul_apply,smul_eq_mul,patchAngularVolume]
  change (∫⁻ r, ordinaryPhysicalWeightedChildren f g r ∂(M.prod ν).map (Sigma.mk p)) = _
  rw [lintegral_map (measurable_ordinaryPhysicalWeightedChildren f hg)
    (WP.V5.BC.measurable_sigma_inclusion p)]
  change (∫⁻ r : Coordinates z.shape × (J → FiniteTree),
    ∑ j : J, ordinaryPhysicalChildWeight f p j * g (r.2 j) ∂M.prod ν) = _
  have hg' (j : J) : Measurable (fun r : Coordinates z.shape × (J → FiniteTree) => g (r.2 j)) :=
    hg.comp ((measurable_pi_apply j).comp measurable_snd)
  have hTerm (j : J) : Measurable
      (fun r : Coordinates z.shape × (J → FiniteTree) =>
        ordinaryPhysicalChildWeight f p j * g (r.2 j)) :=
    measurable_const.mul (hg' j)
  rw [lintegral_finsetSum _ (fun j _ => hTerm j)]
  have hInt' (j : J) : (∫⁻ r : Coordinates z.shape × (J → FiniteTree),
      ordinaryPhysicalChildWeight f p j * g (r.2 j) ∂M.prod ν) =
      ordinaryPhysicalChildWeight f p j * (M univ * ∫⁻ t, g t ∂μ) := by
    rw [lintegral_const_mul _ (hg' j),hInt j]
  simp_rw [hInt']
  rw [← Finset.sum_mul,hM]
  ac_rfl

/-- The original critical half-type tree's weighted sum over actual finite
ancestry paths has exactly the independent one-step product expectation. -/
theorem actualOrdinaryPhysicalGenerationWeight_integral (f : ℕ → ℝ≥0∞) (h : ℕ) :
    (∫⁻ t, actualOrdinaryPhysicalGenerationWeight f h t ∂criticalTreeMeasure (Real.pi / 2)) =
      (actualOrdinaryPhysicalOneStepMass f)^h := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  induction h with
  | zero =>
    change (∫⁻ _ : FiniteTree, (1:ℝ≥0∞) ∂μ) = _
    simp
  | succ h ih =>
    let g := actualOrdinaryPhysicalGenerationWeight f h
    have hg := measurable_actualOrdinaryPhysicalGenerationWeight f h
    change (∫⁻ t, ordinaryPhysicalWeightedChildren f g (ordinaryRootReadout t) ∂μ) = _
    rw [← lintegral_map (measurable_ordinaryPhysicalWeightedChildren f hg)
      measurable_ordinaryRootReadout,ordinaryCriticalHalf_map_rootReadout,lintegral_sum_measure]
    calc
      _ = ∑' p : OrdinaryRootTag,
          ((patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
            ∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinaryPhysicalChildWeight f p j) *
              (actualOrdinaryPhysicalOneStepMass f)^h := by
        apply tsum_congr
        intro p
        rw [ordinaryPhysicalWeightedChildren_component_integral _ f hg]
        exact congrArg (_ * ·) ih
      _ = _ := by
        rw [ENNReal.tsum_mul_right,pow_succ]
        exact mul_comm ..

end WP.V5.Brownian.BC.OrdinaryOffspring
