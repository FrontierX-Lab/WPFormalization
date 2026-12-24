import Mathlib.MeasureTheory.Group.Prod
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformExcursionHeight

/-! Actual height and minimum coordinates after rotating a bridge to its lowest gap. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

abbrev TwoAnchorRootCoordinates := ℝ × ℝ × ℝ

private abbrev μ : Measure ℝ := volume
private abbrev ν : Measure TwoAnchorRootCoordinates := μ.prod (μ.prod μ)

/-- With the lower minimum in the first original gap, the old interior anchor comes first. -/
def twoAnchorRotateFirst (p : TwoAnchorRootCoordinates) : TwoAnchorRootCoordinates :=
  (p.1 - p.2.1, -p.2.1, p.2.2 - p.2.1)

/-- With the lower minimum in the second original gap, the old zero root comes first. -/
def twoAnchorRotateSecond (p : TwoAnchorRootCoordinates) : TwoAnchorRootCoordinates :=
  (-p.2.2, p.1 - p.2.2, p.2.1 - p.2.2)

private def swapFirstTwo (p : TwoAnchorRootCoordinates) : TwoAnchorRootCoordinates :=
  (p.2.1, p.1, p.2.2)

private theorem measurePreserving_swapFirstTwo :
    MeasurePreserving swapFirstTwo ν ν := by
  have hAssoc := measurePreserving_prodAssoc μ μ μ
  have hInv := hAssoc.symm MeasurableEquiv.prodAssoc
  have hSwap : MeasurePreserving
      (Prod.map Prod.swap id : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ)
      ((μ.prod μ).prod μ) ((μ.prod μ).prod μ) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)
  exact hAssoc.comp (hSwap.comp hInv)

private def shiftByFirstMinimum (p : TwoAnchorRootCoordinates) : TwoAnchorRootCoordinates :=
  (-p.2.1, p.1 - p.2.1, p.2.2 - p.2.1)

private theorem measurePreserving_shiftByFirstMinimum :
    MeasurePreserving shiftByFirstMinimum ν ν := by
  let g (a : ℝ) (p : ℝ × ℝ) := (p.1 - a, p.2 - a)
  have hg : Measurable (Function.uncurry g) := by unfold g; fun_prop
  have hgLaw (a : ℝ) : (μ.prod μ).map (g a) = μ.prod μ := by
    have hτ : MeasurePreserving (fun x : ℝ => x - a) μ μ :=
      measurePreserving_sub_right μ a
    exact (hτ.prod hτ).map_eq
  have hSkew := (Measure.measurePreserving_neg μ).skew_product hg
    (Filter.Eventually.of_forall hgLaw)
  exact hSkew.comp measurePreserving_swapFirstTwo

/-- The physical first-gap change preserves the original three-dimensional product measure. -/
theorem measurePreserving_twoAnchorRotateFirst :
    MeasurePreserving twoAnchorRotateFirst ν ν :=
  measurePreserving_swapFirstTwo.comp measurePreserving_shiftByFirstMinimum

/-- The physical second-gap change preserves the same product measure. -/
theorem measurePreserving_twoAnchorRotateSecond :
    MeasurePreserving twoAnchorRotateSecond ν ν :=
  measurePreserving_shiftByFirstMinimum.comp
    ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)

/-- Support of the original signed two-gap readout in the first-minimum branch. -/
def twoAnchorFirstGapSupport : Set TwoAnchorRootCoordinates :=
  {p | p.2.1 < p.2.2 ∧ p.2.2 < min 0 p.1}

/-- Support of the original signed two-gap readout in the second-minimum branch. -/
def twoAnchorSecondGapSupport : Set TwoAnchorRootCoordinates :=
  {p | p.2.2 < p.2.1 ∧ p.2.1 < min 0 p.1}

/-- The genuine positive three-gap support on the original excursion. -/
def twoAnchorExcursionGapSupport : Set TwoAnchorRootCoordinates :=
  {p | 0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1}

theorem measurableSet_twoAnchorExcursionGapSupport :
    MeasurableSet twoAnchorExcursionGapSupport :=
  (measurableSet_lt measurable_const measurable_snd.snd).inter
    (measurableSet_lt measurable_snd.snd (measurable_fst.min measurable_snd.fst))

/-- In the first-minimum branch the signed support becomes the positive excursion support. -/
theorem twoAnchorRotateFirst_preimage :
    twoAnchorRotateFirst ⁻¹' twoAnchorExcursionGapSupport = twoAnchorFirstGapSupport := by
  ext p
  change (0 < p.2.2 - p.2.1 ∧ p.2.2 - p.2.1 < min (p.1 - p.2.1) (-p.2.1)) ↔
    p.2.1 < p.2.2 ∧ p.2.2 < min 0 p.1
  rw [lt_min_iff, lt_min_iff]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- In the second-minimum branch the same positive support is recovered. -/
theorem twoAnchorRotateSecond_preimage :
    twoAnchorRotateSecond ⁻¹' twoAnchorExcursionGapSupport = twoAnchorSecondGapSupport := by
  ext p
  change (0 < p.2.1 - p.2.2 ∧ p.2.1 - p.2.2 < min (-p.2.2) (p.1 - p.2.2)) ↔
    p.2.2 < p.2.1 ∧ p.2.1 < min 0 p.1
  rw [lt_min_iff, lt_min_iff]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The total of the signed bridge gap lengths equals the total of the three positive
excursion gap lengths after rotating the zigzag to its lower minimum. -/
theorem twoAnchor_gapSum_preserved (p : TwoAnchorRootCoordinates) :
    let total (q : TwoAnchorRootCoordinates) := q.1 + (q.1 + q.2.1 - 2 * q.2.2) + q.2.1
    let d := (p.1 - 2 * p.2.1) + (p.1 - 2 * p.2.2)
    total (twoAnchorRotateFirst p) = d ∧ total (twoAnchorRotateSecond p) = d := by
  dsimp only [twoAnchorRotateFirst, twoAnchorRotateSecond]
  constructor <;> ring

end WP.V5.Brownian.MeasuredReroot
