import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRootJointLaw
import Mathlib.MeasureTheory.Integral.Pi

import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingStep

/-! The actual original ordinary ancestry has the independent product
expectation for its right-sibling counts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

attribute [local instance] ordinaryRootBlackSlotFintype

private def ordinarySiblingChildWeight (f : ℕ → ℝ≥0∞) (p : OrdinaryRootTag)
    (j : OrdinaryRootBlackSlot p.1 p.2) : ℝ≥0∞ :=
  f (ordinaryRootRightSiblingCount p j)

private def ordinarySiblingWeightedChildren (f : ℕ → ℝ≥0∞) (g : FiniteTree → ℝ≥0∞)
    (r : OrdinaryRootForest) : ℝ≥0∞ :=
  ∑ j : OrdinaryRootBlackSlot r.1.1 r.1.2, ordinarySiblingChildWeight f r.1 j * g (r.2.2 j)

private theorem measurable_ordinarySiblingWeightedChildren (f : ℕ → ℝ≥0∞)
    {g : FiniteTree → ℝ≥0∞} (hg : Measurable g) :
    Measurable (ordinarySiblingWeightedChildren f g) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun z : Coordinates p.1 × (OrdinaryRootBlackSlot p.1 p.2 → FiniteTree) =>
    ∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinarySiblingChildWeight f p j * g (z.2 j))
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul
    (hg.comp ((measurable_pi_apply j).comp measurable_snd))

/-- Sum the product of the actual right-sibling weights along all
ordinary ancestral paths at the indicated generation. -/
def actualOrdinaryRightSiblingGenerationWeight (f : ℕ → ℝ≥0∞) : ℕ → FiniteTree → ℝ≥0∞
  | 0, _ => 1
  | h + 1, t => ordinarySiblingWeightedChildren f (actualOrdinaryRightSiblingGenerationWeight f h)
      (ordinaryRootReadout t)

theorem measurable_actualOrdinaryRightSiblingGenerationWeight (f : ℕ → ℝ≥0∞) (h : ℕ) :
    Measurable (actualOrdinaryRightSiblingGenerationWeight f h) := by
  induction h with
  | zero => exact measurable_const
  | succ h ih =>
    exact (measurable_ordinarySiblingWeightedChildren f ih).comp measurable_ordinaryRootReadout

private theorem ordinarySiblingWeightedChildren_component_integral (p : OrdinaryRootTag)
    (f : ℕ → ℝ≥0∞) {g : FiniteTree → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, ordinarySiblingWeightedChildren f g r ∂ordinaryRootJointComponent p) =
      (patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
        (∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinarySiblingChildWeight f p j) *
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
  change (∫⁻ r, ordinarySiblingWeightedChildren f g r ∂(M.prod ν).map (Sigma.mk p)) = _
  rw [lintegral_map (measurable_ordinarySiblingWeightedChildren f hg)
    (WP.V5.BC.measurable_sigma_inclusion p)]
  change (∫⁻ r : Coordinates z.shape × (J → FiniteTree),
    ∑ j : J, ordinarySiblingChildWeight f p j * g (r.2 j) ∂M.prod ν) = _
  have hg' (j : J) : Measurable (fun r : Coordinates z.shape × (J → FiniteTree) => g (r.2 j)) :=
    hg.comp ((measurable_pi_apply j).comp measurable_snd)
  have hTerm (j : J) : Measurable
      (fun r : Coordinates z.shape × (J → FiniteTree) =>
        ordinarySiblingChildWeight f p j * g (r.2 j)) :=
    measurable_const.mul (hg' j)
  rw [lintegral_finsetSum _ (fun j _ => hTerm j)]
  have hInt' (j : J) : (∫⁻ r : Coordinates z.shape × (J → FiniteTree),
      ordinarySiblingChildWeight f p j * g (r.2 j) ∂M.prod ν) =
      ordinarySiblingChildWeight f p j * (M univ * ∫⁻ t, g t ∂μ) := by
    rw [lintegral_const_mul _ (hg' j),hInt j]
  simp_rw [hInt']
  rw [← Finset.sum_mul,hM]
  ac_rfl

/-- The original critical half-type tree's weighted sum over actual finite
ancestry paths has exactly the independent one-step product expectation. -/
theorem actualOrdinaryRightSiblingGenerationWeight_integral (f : ℕ → ℝ≥0∞) (h : ℕ) :
    (∫⁻ t, actualOrdinaryRightSiblingGenerationWeight f h t ∂criticalTreeMeasure (Real.pi / 2)) =
      (actualOrdinaryRightSiblingOneStepMass f)^h := by
  let μ := criticalTreeMeasure (Real.pi / 2)
  let : IsProbabilityMeasure μ :=
    CriticalNormalization.actual_criticalTreeMeasure_probability halfType.val halfType.property
  induction h with
  | zero =>
    change (∫⁻ _ : FiniteTree, (1:ℝ≥0∞) ∂μ) = _
    simp
  | succ h ih =>
    let g := actualOrdinaryRightSiblingGenerationWeight f h
    have hg := measurable_actualOrdinaryRightSiblingGenerationWeight f h
    change (∫⁻ t, ordinarySiblingWeightedChildren f g (ordinaryRootReadout t) ∂μ) = _
    rw [← lintegral_map (measurable_ordinarySiblingWeightedChildren f hg)
      measurable_ordinaryRootReadout,ordinaryCriticalHalf_map_rootReadout,lintegral_sum_measure]
    calc
      _ = ∑' p : OrdinaryRootTag,
          ((patchWeight (ordinaryRootTagPatch p) * patchAngularVolume (ordinaryRootTagPatch p)) *
            ∑ j : OrdinaryRootBlackSlot p.1 p.2, ordinarySiblingChildWeight f p j) *
              (actualOrdinaryRightSiblingOneStepMass f)^h := by
        apply tsum_congr
        intro p
        rw [ordinarySiblingWeightedChildren_component_integral _ f hg]
        exact congrArg (_ * ·) ih
      _ = _ := by
        rw [ENNReal.tsum_mul_right,pow_succ]
        exact mul_comm ..

/-- Each actual right-sibling ancestry product is bounded by the
weighted count at the corresponding exact generation. -/
theorem actualOrdinaryRightSiblingPaths_prod_le_generation (t : OrdinaryExplorationTree)
    (f : ℕ → ℝ≥0∞) (p : List ℕ) (hp : p ∈ actualOrdinaryRightSiblingPaths t) :
    (p.map f).prod ≤ actualOrdinaryRightSiblingGenerationWeight f p.length t.val.val := by
  induction p generalizing t with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨j, u, hu, ha, hp⟩ := actualOrdinaryRightSiblingPaths_cons t a p hp
    let r := ordinaryRootReadout t.val.val
    let w (k : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
      f (ordinaryRootRightSiblingCount r.1 k) *
        actualOrdinaryRightSiblingGenerationWeight f p.length (r.2.2 k)
    change f a * (p.map f).prod ≤ ∑ k, w k
    calc
      _ ≤ w j := by
        change u.val.val = r.2.2 j at hu
        change a = ordinaryRootRightSiblingCount r.1 j at ha
        dsimp [w]
        rw [ha, ← hu]
        exact mul_le_mul_of_nonneg_left (ih u hp) bot_le
      _ ≤ _ := Finset.single_le_sum (f := w) (fun _ _ => bot_le) (Finset.mem_univ j)

private theorem list_sibling_exp_prod (p : List ℕ) (rate c : ℝ) :
    (p.map (fun a : ℕ => ENNReal.ofReal (Real.exp (rate * ((a : ℝ) - c))))).prod =
      ENNReal.ofReal (Real.exp (rate * ((p.sum : ℝ) - c * (p.length : ℝ)))) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.prod_cons, ih, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    congr 2
    ring

/-- The actual original ancestry contains a path of exact generation h
whose centered right-sibling sum satisfies the signed threshold. -/
def actualOrdinaryRightSiblingPathTailSet (h : ℕ) (rate c a : ℝ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ p ∈ actualOrdinaryRightSiblingPaths u, p.length = h ∧
      a ≤ rate * ((p.sum : ℝ) - c * (p.length : ℝ))}

/-- Finite Chernoff bound on the original right-sibling sum at any exact
generation, with the original rooted offspring-step mass. -/
theorem actualOrdinaryRightSiblingPathTailSet_measure_le (h : ℕ) (rate c a : ℝ) :
    criticalTreeMeasure (Real.pi / 2) (actualOrdinaryRightSiblingPathTailSet h rate c a) ≤
      (actualOrdinaryRightSiblingOneStepMass
        (fun k => ENNReal.ofReal (Real.exp (rate * ((k : ℝ) - c)))))^h /
        ENNReal.ofReal (Real.exp a) := by
  let f (k : ℕ) := ENNReal.ofReal (Real.exp (rate * ((k : ℝ) - c)))
  let W := actualOrdinaryRightSiblingGenerationWeight f h
  have hSet : actualOrdinaryRightSiblingPathTailSet h rate c a ⊆
      {t | ENNReal.ofReal (Real.exp a) ≤ W t} := by
    rintro t ⟨u,rfl,p,hp,hh,ha⟩
    calc
      _ ≤ (p.map f).prod := by
        rw [show (p.map f).prod = _ from list_sibling_exp_prod p rate c]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ha)
      _ ≤ _ := by
        simpa only [hh] using actualOrdinaryRightSiblingPaths_prod_le_generation u f p hp
  have hMarkov := meas_ge_le_lintegral_div
    (μ := criticalTreeMeasure (Real.pi / 2))
    (measurable_actualOrdinaryRightSiblingGenerationWeight f h).aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).ne' (ENNReal.ofReal_ne_top (r := Real.exp a))
  rw [actualOrdinaryRightSiblingGenerationWeight_integral] at hMarkov
  exact (measure_mono hSet).trans hMarkov

private theorem randomOrdinaryWeightedChildren_integral (f : ℕ → ℝ≥0∞)
    {g : FiniteTree → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, ordinarySiblingWeightedChildren f g (ordinaryRootReadout t)
      ∂criticalTreeMeasure (Real.pi / 2)) =
      actualOrdinaryRightSiblingOneStepMass f *
        ∫⁻ t, g t ∂criticalTreeMeasure (Real.pi / 2) := by
  rw [← lintegral_map (measurable_ordinarySiblingWeightedChildren f hg)
    measurable_ordinaryRootReadout,ordinaryCriticalHalf_map_rootReadout,lintegral_sum_measure]
  simp_rw [ordinarySiblingWeightedChildren_component_integral _ f hg]
  rw [ENNReal.tsum_mul_right]
  rfl

/-- Sum the actual weights on k edges of a branch beginning at depth d,
with weight one before the segment's actual start. -/
def actualOrdinaryRightSiblingSegmentWeight (f : ℕ → ℝ≥0∞) :
    ℕ → ℕ → FiniteTree → ℝ≥0∞
  | 0, k, t => actualOrdinaryRightSiblingGenerationWeight f k t
  | d + 1, k, t => ordinarySiblingWeightedChildren (fun _ => 1)
      (actualOrdinaryRightSiblingSegmentWeight f d k) (ordinaryRootReadout t)

theorem measurable_actualOrdinaryRightSiblingSegmentWeight (f : ℕ → ℝ≥0∞) (d k : ℕ) :
    Measurable (actualOrdinaryRightSiblingSegmentWeight f d k) := by
  induction d with
  | zero => exact measurable_actualOrdinaryRightSiblingGenerationWeight f k
  | succ d ih =>
    exact (measurable_ordinarySiblingWeightedChildren (fun _ => 1) ih).comp
      measurable_ordinaryRootReadout

/-- Starting at a later actual generation leaves the expected segment
weight unchanged because the true ordinary offspring mean is one. -/
theorem actualOrdinaryRightSiblingSegmentWeight_integral (f : ℕ → ℝ≥0∞) (d k : ℕ) :
    (∫⁻ t, actualOrdinaryRightSiblingSegmentWeight f d k t
      ∂criticalTreeMeasure (Real.pi / 2)) = (actualOrdinaryRightSiblingOneStepMass f)^k := by
  induction d with
  | zero => exact actualOrdinaryRightSiblingGenerationWeight_integral f k
  | succ d ih =>
    change (∫⁻ t, ordinarySiblingWeightedChildren (fun _ => 1)
      (actualOrdinaryRightSiblingSegmentWeight f d k) (ordinaryRootReadout t)
      ∂criticalTreeMeasure (Real.pi / 2)) = _
    rw [randomOrdinaryWeightedChildren_integral _
      (measurable_actualOrdinaryRightSiblingSegmentWeight f d k),
      actualOrdinaryRightSiblingOneStepMass_one,ih,one_mul]

/-- Any actual ancestor-to-descendant segment is one of the terms in
its exact-depth weighted generation sum. -/
theorem actualOrdinaryRightSiblingSegment_prod_le (f : ℕ → ℝ≥0∞)
    (d : ℕ) (t : OrdinaryExplorationTree) (p : List ℕ) (hp : p ∈ actualOrdinaryRightSiblingPaths t)
    (hD : d ≤ p.length) :
    ((p.drop d).map f).prod ≤ actualOrdinaryRightSiblingSegmentWeight f d (p.length-d) t.val.val := by
  induction d generalizing t p with
  | zero => simpa only [List.drop_zero,Nat.sub_zero,actualOrdinaryRightSiblingSegmentWeight] using
      actualOrdinaryRightSiblingPaths_prod_le_generation t f p hp
  | succ d ih =>
    cases p with
    | nil => simp at hD
    | cons a p =>
      obtain ⟨j,u,hu,_,hTail⟩ := actualOrdinaryRightSiblingPaths_cons t a p hp
      let r := ordinaryRootReadout t.val.val
      let W (j' : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
        ordinarySiblingChildWeight (fun _ => 1) r.1 j' *
          actualOrdinaryRightSiblingSegmentWeight f d (p.length-d) (r.2.2 j')
      have hLen : d ≤ p.length := Nat.le_of_succ_le_succ hD
      have hSub : (a :: p).length - (d + 1) = p.length-d := by
        simp only [List.length_cons]
        omega
      rw [List.drop_succ_cons,hSub,actualOrdinaryRightSiblingSegmentWeight]
      change ((p.drop d).map f).prod ≤ ∑ j', W j'
      calc
        _ ≤ W j := by
          change u.val.val = r.2.2 j at hu
          simpa only [W,ordinarySiblingChildWeight,one_mul,← hu] using ih u p hTail hLen
        _ ≤ _ := Finset.single_le_sum (f := W) (fun _ _ => bot_le) (Finset.mem_univ j)

/-- The original tree contains a true segment of length k beginning at
ordinary depth d with a signed right-sibling discrepancy at least a. -/
def actualOrdinaryRightSiblingSegmentTailSet (d k : ℕ) (rate c a : ℝ) : Set FiniteTree :=
  {t | ∃ u : OrdinaryExplorationTree, u.val.val = t ∧
    ∃ p ∈ actualOrdinaryRightSiblingPaths u, p.length = d+k ∧
      a ≤ rate * (((p.drop d).sum : ℝ) - c * (k : ℝ))}

/-- Exact-segment Chernoff bound with the original offspring-step mass.
Its right side is independent of the segment's starting depth. -/
theorem actualOrdinaryRightSiblingSegmentTailSet_measure_le (d k : ℕ) (rate c a : ℝ) :
    criticalTreeMeasure (Real.pi / 2) (actualOrdinaryRightSiblingSegmentTailSet d k rate c a) ≤
      (actualOrdinaryRightSiblingOneStepMass
        (fun j => ENNReal.ofReal (Real.exp (rate * ((j : ℝ) - c)))))^k /
        ENNReal.ofReal (Real.exp a) := by
  let f (j : ℕ) := ENNReal.ofReal (Real.exp (rate * ((j : ℝ) - c)))
  let W := actualOrdinaryRightSiblingSegmentWeight f d k
  have hSet : actualOrdinaryRightSiblingSegmentTailSet d k rate c a ⊆
      {t | ENNReal.ofReal (Real.exp a) ≤ W t} := by
    rintro t ⟨u,rfl,p,hp,hLen,ha⟩
    have hd : d ≤ p.length := by omega
    have hk : p.length - d = k := by omega
    have hDrop : (p.drop d).length = k := by simp [hk]
    calc
      _ ≤ ((p.drop d).map f).prod := by
        rw [show ((p.drop d).map f).prod = _ from list_sibling_exp_prod (p.drop d) rate c,hDrop]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ha)
      _ ≤ _ := by simpa only [hk] using actualOrdinaryRightSiblingSegment_prod_le f d u p hp hd
  have hMarkov := meas_ge_le_lintegral_div
    (μ := criticalTreeMeasure (Real.pi / 2))
    (measurable_actualOrdinaryRightSiblingSegmentWeight f d k).aemeasurable
    (ENNReal.ofReal_pos.mpr (Real.exp_pos a)).ne' (ENNReal.ofReal_ne_top (r := Real.exp a))
  rw [actualOrdinaryRightSiblingSegmentWeight_integral] at hMarkov
  exact (measure_mono hSet).trans hMarkov

end WP.V5.Brownian.BC.OrdinaryOffspring
