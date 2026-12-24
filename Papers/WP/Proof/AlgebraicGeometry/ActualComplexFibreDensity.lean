import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSupportedHeight

/-! Transfer of compactly supported densities between different disk
partitions. It suffices to compare the charts where both local weights
are nonzero. A chart carrying zero density needs no neighbour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative


open MeasureTheory

namespace Density

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Partition (ι : Type) where
  wt : ι → ℂ → ℝ
  continuous : ∀ i, Continuous (wt i)
  compact : ∀ i, HasCompactSupport (wt i)

variable (U : Partition ι) (V : Partition κ) (f : ι → ℂ → ℝ) (g : κ → ℂ → ℝ)

def Partition.integral (U : Partition ι) (f : ι → ℂ → ℝ) :=
  ∑ i, ∫ z, U.wt i z * f i z

structure Coordinate (w v f g : ℂ → ℝ) where
  change : OpenPartialHomeomorph ℂ ℂ
  differentiable : ∀ z ∈ change.source, DifferentiableAt ℂ change z
  left : ℂ → ℝ
  right : ℂ → ℝ
  cl : Continuous left
  cr : Continuous right
  from_left : ∀ z, w z ≠ 0 → left z ≠ 0 → z ∈ change.source
  from_right : ∀ z, v z ≠ 0 → right z ≠ 0 → z ∈ change.target
  read : ∀ z ∈ change.source, left z = v (change z) ∧ w z = right (change z)
  density : ∀ z ∈ change.source, w z ≠ 0 → left z ≠ 0 →
    f z = |(fderiv ℝ change z).det| * g (change z)

structure Transfer where
  coord : ∀ i j, Coordinate (U.wt i) (V.wt j) (f i) (g j)
  source : ∀ i z, U.wt i z ≠ 0 → f i z ≠ 0 → (∑ j, (coord i j).left z) = 1
  target : ∀ j z, V.wt j z ≠ 0 → g j z ≠ 0 → (∑ i, (coord i j).right z) = 1

theorem Coordinate.pair {w v f g : ℂ → ℝ} (T : Coordinate w v f g) :
    (∫ z, w z * f z * T.left z) = ∫ z, v z * g z * T.right z := by
  have hx : ∀ z ∉ T.change.source, w z * f z * T.left z = 0 := by
    intro z hz
    by_cases he : w z = 0
    · rw [he,zero_mul,zero_mul]
    rw [show T.left z = 0 from
      Classical.byContradiction (fun h => hz (T.from_left z he h)), mul_zero]
  have hy : ∀ z ∉ T.change.target, v z * g z * T.right z = 0 := by
    intro z hz
    by_cases he : v z = 0
    · rw [he,zero_mul,zero_mul]
    rw [show T.right z = 0 from
      Classical.byContradiction (fun h => hz (T.from_right z he h)), mul_zero]
  have hd (z) (hz : z ∈ T.change.source) :=
    ((T.differentiable z hz).restrictScalars ℝ).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hx,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hy,
    integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  apply setIntegral_congr_fun T.change.open_source.measurableSet
  intro z hz
  change w z * f z * T.left z = |(fderiv ℝ T.change z).det| •
    (v (T.change z) * g (T.change z) * T.right (T.change z))
  rw [← (T.read z hz).1, ← (T.read z hz).2, smul_eq_mul]
  by_cases hw : w z = 0
  · simp [hw]
  by_cases hl : T.left z = 0
  · simp [hl]
  rw [T.density z hz hw hl]
  ring

theorem decompose (h : ∀ i, Continuous (f i)) (b : ι → κ → ℂ → ℝ)
    (hb : ∀ i j, Continuous (b i j))
    (hs : ∀ i z, U.wt i z ≠ 0 → f i z ≠ 0 → (∑ j, b i j z) = 1) :
    U.integral f = ∑ i, ∑ j, ∫ z, U.wt i z * f i z * b i j z := by
  apply Finset.sum_congr rfl
  intro i _
  have hi (j : κ) : Integrable (fun z => U.wt i z * f i z * b i j z) :=
    (((U.continuous i).mul (h i)).mul (hb i j)).integrable_of_hasCompactSupport
      ((U.compact i).mul_right.mul_right)
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.mul_sum]
  by_cases hw : U.wt i z = 0
  · simp [hw]
  by_cases hf : f i z = 0
  · simp [hf]
  rw [hs i z hw hf,mul_one]

theorem Transfer.integral {U : Partition ι} {V : Partition κ}
    {f : ι → ℂ → ℝ} {g : κ → ℂ → ℝ} (T : Transfer U V f g)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    U.integral f = V.integral g := by
  rw [decompose U f hf (fun i j => (T.coord i j).left) (fun i j => (T.coord i j).cl) T.source,
    decompose V g hg (fun j i => (T.coord i j).right) (fun j i => (T.coord i j).cr) T.target,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => (T.coord i j).pair

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
