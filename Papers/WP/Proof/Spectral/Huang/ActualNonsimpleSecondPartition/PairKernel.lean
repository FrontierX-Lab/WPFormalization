import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairRepresentatives
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Weighted Borel counting of the actual ordered nonsimple deck classes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.NSSecond

open Set MeasureTheory ProbabilityTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.AxisIntersection WP.V5.Local.SamplingCounting
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped ENNReal BigOperators

/-- The literal repetition weight as a function of the positive primitive
length, including the original inclusive repetition cutoff. -/
def weightAtLength (f : ℝ → ℝ) (T L : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊T/L⌋₊, L*f ((k:ℝ)*L)/Real.sinh ((k:ℝ)*L/2)

theorem measurable_weightAtLength (f : ℝ → ℝ) (hf : Measurable f) (T : ℝ) :
    Measurable (weightAtLength f T) := by
  let w (p : ℝ × ℕ) : ℝ :=
    ∑ k ∈ Finset.Icc 1 p.2, p.1*f ((k:ℝ)*p.1)/Real.sinh ((k:ℝ)*p.1/2)
  have hw : Measurable w := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun L : ℝ => ∑ k ∈ Finset.Icc 1 n, L*f ((k:ℝ)*L)/Real.sinh ((k:ℝ)*L/2))
    apply Finset.measurable_sum
    intro k _hk
    change Measurable (fun L : ℝ => L*f ((k:ℝ)*L)/Real.sinh ((k:ℝ)*L/2))
    fun_prop
  have hFloor : Measurable (fun L : ℝ => ⌊T/L⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.div measurable_id)
  exact hw.comp (measurable_id.prodMk hFloor)

/-- An actual nonsimple primitive class present in the literal length
window, represented once in the original deck group. -/
def nativeNonsimpleClassShort (T : ℝ) : Set (SurfaceGroup × PSL2) :=
  {p | IsPrimitiveIn p.1.val.group p.2 ∧ IsAxial p.2 ∧
    ¬hasSimpleWaistTrace p.1 p.2 ∧ canonicalDeckRepresentative p.1 p.2 ∧ pslWaistLength p.2 ≤ T}

theorem measurableSet_nativeNonsimpleClassShort (T : ℝ) :
    MeasurableSet (nativeNonsimpleClassShort T) :=
  measurableSet_primitiveRelation.inter ((measurableSet_isAxial.preimage measurable_snd).inter
    (measurableSet_hasSimpleWaistTrace.compl.inter (measurableSet_canonicalDeckRepresentative.inter
      (measurableSet_le (measurable_pslWaistLength.comp measurable_snd) measurable_const))))

/-- Ordered pairs of these original classes, retaining coincident images. -/
def nativeIntersectingClassPairs (T : ℝ) : Set ((SurfaceGroup × PSL2) × PSL2) :=
  {p | p.1 ∈ nativeNonsimpleClassShort T ∧ (p.1.1,p.2) ∈ nativeNonsimpleClassShort T ∧
    pairAxesMeet p.1.1 p.1.2 p.2}

theorem measurableSet_nativeIntersectingClassPairs (T : ℝ) :
    MeasurableSet (nativeIntersectingClassPairs T) := by
  have h₀ := (measurableSet_nativeNonsimpleClassShort T).preimage
    (measurable_fst : Measurable (Prod.fst : (SurfaceGroup × PSL2) × PSL2 → _))
  have h₁ := (measurableSet_nativeNonsimpleClassShort T).preimage
    (measurable_fst.fst.prodMk measurable_snd :
      Measurable (fun p : (SurfaceGroup × PSL2) × PSL2 => (p.1.1,p.2)))
  have h₂ := measurableSet_pairAxesMeet.preimage
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd) :
      Measurable (fun p : (SurfaceGroup × PSL2) × PSL2 => (p.1.1,p.1.2,p.2)))
  exact h₀.inter (h₁.inter h₂)

/-- Ordered counting against the actual group kernel in each coordinate.
The same two representatives are selected in both slots. -/
def nativeIntersectingPairIntegral (T : ℝ) (F : ((SurfaceGroup × PSL2) × PSL2) → ℝ≥0∞)
    (Γ : SurfaceGroup) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, (nativeIntersectingClassPairs T).indicator F ((Γ,a),b)
    ∂subgroupCounting Γ.val ∂subgroupCounting Γ.val

theorem measurable_nativeIntersectingPairIntegral (T : ℝ)
    (F : ((SurfaceGroup × PSL2) × PSL2) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (nativeIntersectingPairIntegral T F) := by
  have hIndicator := hF.indicator (measurableSet_nativeIntersectingClassPairs T)
  have hInner := hIndicator.lintegral_kernel_prod_right'
    (κ := subgroupCountingKernel.comap
      (Prod.fst : SurfaceGroup × PSL2 → SurfaceGroup) measurable_fst)
  exact hInner.lintegral_kernel_prod_right' (κ := subgroupCountingKernel)

end WP.V5.NSSecond
