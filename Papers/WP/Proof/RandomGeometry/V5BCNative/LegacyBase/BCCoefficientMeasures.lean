import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixCellFactorization
import Mathlib.Data.Nat.Pairing

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

def shapeCode : Shape → ℕ
  | .nil => 0
  | .node () l r => Nat.pair (shapeCode l) (shapeCode r) + 1

theorem shapeCode_injective : Function.Injective shapeCode := by
  intro s
  induction s with
  | nil =>
    intro t ht
    cases t with
    | nil => rfl
    | node a l r => cases a; simp [shapeCode] at ht
  | node a l r hl hr =>
    cases a
    intro t ht
    cases t with
    | nil => simp only [shapeCode, Nat.add_one_ne_zero] at ht
    | node a u v =>
      cases a
      have hp := Nat.pair_eq_pair.mp (Nat.add_right_cancel ht)
      exact congrArg₂ (BinaryTree.node ()) (hl hp.1) (hr hp.2)

instance shape_countable : Countable Shape := shapeCode_injective.countable

/-- The actual finite-cell coefficient, before any Bessel or critical normalization. -/
def treeCoefficient (N : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  ∑' t : Shape, if t.numLeaves = N then cellMeasure θ t univ else 0

@[fun_prop]
theorem measurable_cellMass (t : Shape) : Measurable (fun θ ↦ cellMeasure θ t univ) := by
  have hm := measurable_measure_prodMk_left (ν := angleVolume t)
    (measurableSet_admissible_joint t)
  convert hm using 1
  funext θ
  rw [cellMeasure, Measure.restrict_apply_univ]
  apply congrArg (angleVolume t)
  ext x
  rfl

@[fun_prop]
theorem measurable_treeCoefficient (N : ℕ) : Measurable (treeCoefficient N) := by
  unfold treeCoefficient
  apply Measurable.tsum
  intro t
  split_ifs
  · exact measurable_cellMass t
  · exact measurable_const

theorem treeCoefficient_zero (θ : ℝ) : treeCoefficient 0 θ = 0 := by
  unfold treeCoefficient
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  simp only [ite_eq_right (Nat.ne_of_gt t.numLeaves_pos)]

@[fun_prop]
theorem measurable_prefixCellDensity (θ : ℝ) (c : PrefixContext Unit) (t : Shape) :
    Measurable (prefixCellDensity θ c t) :=
  measurable_measure_prodMk_left (measurableSet_prefixDomain θ c t)

/-- Fixed whole-tree size, same actual prefix map and the actual uniform-tip mass. -/
def finitePrefixTerm (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) (t : Shape) :
    Measure (Coordinates (c.plug .nil)) :=
  if (c.plug t).numLeaves = N then
    ((t.numLeaves : ℝ≥0∞) / N) •
      (cellMeasure θ (c.plug t)).map (fun x ↦ (splitContext c t x).1)
  else 0

def finitePrefixTermDensity (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) (t : Shape)
    (p : Coordinates (c.plug .nil)) : ℝ≥0∞ :=
  if (c.plug t).numLeaves = N then
    ((t.numLeaves : ℝ≥0∞) / N) * prefixCellDensity θ c t p else 0

@[fun_prop]
theorem measurable_finitePrefixTermDensity (θ : ℝ) (N : ℕ) (c : PrefixContext Unit)
    (t : Shape) : Measurable (finitePrefixTermDensity θ N c t) := by
  unfold finitePrefixTermDensity
  split_ifs
  · exact measurable_const.mul (measurable_prefixCellDensity θ c t)
  · exact measurable_const

theorem finitePrefixTerm_eq_density (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) (t : Shape) :
    finitePrefixTerm θ N c t =
      (angleVolume (c.plug .nil)).withDensity (finitePrefixTermDensity θ N c t) := by
  unfold finitePrefixTerm finitePrefixTermDensity
  split_ifs
  · rw [map_prefix_cellMeasure]
    exact (withDensity_smul _ (measurable_prefixCellDensity θ c t)).symm
  · exact withDensity_zero.symm

/-- Unnormalized off-cemetery prefix component, summed over all actual terminal shapes. -/
def finitePrefixRaw (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    Measure (Coordinates (c.plug .nil)) :=
  Measure.sum (finitePrefixTerm θ N c)

theorem finitePrefixRaw_eq_density_sum (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    finitePrefixRaw θ N c =
      (angleVolume (c.plug .nil)).withDensity (∑' t : Shape, finitePrefixTermDensity θ N c t) := by
  change Measure.sum (finitePrefixTerm θ N c) = _
  rw [withDensity_tsum (fun t ↦ measurable_finitePrefixTermDensity θ N c t)]
  apply congrArg Measure.sum
  funext t
  exact finitePrefixTerm_eq_density θ N c t

open Classical in
def finitePrefixDensity (θ : ℝ) (N : ℕ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) : ℝ≥0∞ :=
  (((N - c.sideLeaves : ℕ) : ℝ≥0∞) / N) *
    if Admissible θ (c.plug .nil) p then
      treeCoefficient (N - c.sideLeaves) (terminalType θ c p) else 0

theorem finitePrefix_density_sum_apply (θ : ℝ) (N : ℕ) (c : PrefixContext Unit)
    (p : Coordinates (c.plug .nil)) :
    (∑' t : Shape, finitePrefixTermDensity θ N c t p) = finitePrefixDensity θ N c p := by
  classical
  by_cases hp : Admissible θ (c.plug .nil) p
  · by_cases hMN : c.sideLeaves < N
    · have hterm : ∀ t : Shape, finitePrefixTermDensity θ N c t p =
          (((N - c.sideLeaves : ℕ) : ℝ≥0∞) / N) *
            (if t.numLeaves = N - c.sideLeaves then
              cellMeasure (terminalType θ c p) t univ else 0) := by
        intro t
        by_cases ht : t.numLeaves = N - c.sideLeaves
        · have hf : (c.plug t).numLeaves = N := by
            rw [PrefixContext.plug_numLeaves]
            omega
          simp only [finitePrefixTermDensity, ite_eq_left hf, prefixCellDensity_eq,
            ite_eq_left hp, ite_eq_left ht]
          rw [ht]
        · have hf : (c.plug t).numLeaves ≠ N := by
            rw [PrefixContext.plug_numLeaves]
            omega
          simp only [finitePrefixTermDensity, ite_eq_right hf, ite_eq_right ht, mul_zero]
      rw [tsum_congr hterm, ENNReal.tsum_mul_left]
      simp only [finitePrefixDensity, ite_eq_left hp, treeCoefficient]
    · have hterm : ∀ t : Shape, finitePrefixTermDensity θ N c t p = 0 := by
        intro t
        have hf : (c.plug t).numLeaves ≠ N := by
          rw [PrefixContext.plug_numLeaves]
          have := t.numLeaves_pos
          omega
        exact ite_eq_right hf
      rw [ENNReal.tsum_eq_zero.mpr hterm]
      simp only [finitePrefixDensity, Nat.sub_eq_zero_of_le (not_lt.mp hMN),
        Nat.cast_zero, ENNReal.zero_div, zero_mul]
  · have hterm : ∀ t : Shape, finitePrefixTermDensity θ N c t p = 0 := by
      intro t
      unfold finitePrefixTermDensity
      split_ifs
      · rw [prefixCellDensity_eq, ite_eq_right hp, mul_zero]
      · rfl
    rw [ENNReal.tsum_eq_zero.mpr hterm]
    simp only [finitePrefixDensity, ite_eq_right hp, mul_zero]

@[fun_prop]
theorem measurable_finitePrefixDensity (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    Measurable (finitePrefixDensity θ N c) := by
  classical
  exact measurable_const.mul (Measurable.ite (measurableSet_admissible θ (c.plug .nil))
    ((measurable_treeCoefficient _).comp (measurable_terminalType θ c)) measurable_const)

/-- Summing the actual omitted shapes produces `a_(N-M)` with the uniform mark factor. -/
theorem finitePrefixRaw_eq_density (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    finitePrefixRaw θ N c =
      (angleVolume (c.plug .nil)).withDensity (finitePrefixDensity θ N c) := by
  rw [finitePrefixRaw_eq_density_sum]
  apply congrArg (fun f : Coordinates (c.plug .nil) → ℝ≥0∞ ↦
    (angleVolume (c.plug .nil)).withDensity f)
  funext p
  rw [Pi.tsum_apply (Pi.summable.mpr fun _ ↦ ENNReal.summable)]
  exact finitePrefix_density_sum_apply θ N c p

/-- The ordinary fixed-size normalization, applied to this off-cemetery component. -/
def finitePrefixComponent (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    Measure (Coordinates (c.plug .nil)) :=
  (treeCoefficient N θ)⁻¹ • finitePrefixRaw θ N c

theorem finitePrefixComponent_eq_density (θ : ℝ) (N : ℕ) (c : PrefixContext Unit) :
    finitePrefixComponent θ N c =
      (angleVolume (c.plug .nil)).withDensity
        (fun p ↦ (treeCoefficient N θ)⁻¹ * finitePrefixDensity θ N c p) := by
  rw [finitePrefixComponent, finitePrefixRaw_eq_density]
  exact (withDensity_smul _ (measurable_finitePrefixDensity θ N c)).symm

end WP.V5.BC
