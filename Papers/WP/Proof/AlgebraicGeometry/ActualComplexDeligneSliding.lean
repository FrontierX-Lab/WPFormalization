import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreEnergyIntegral

/-! Translate every divisor disk by its own labelled analytic root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
open _root_.AlgebraicGeometry CategoryTheory

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F a b}

structure Sliding (C : Cover ι) (L : Disks p q D (ι × ℂ)) where
  label : Fin b → ι
  root : Fin b → ℂ
  chart : ∀ j z, L.chart j z = (label j, root j + z)
  full : ∀ j z, z ∈ closedBall 0 (L.piece j).radius → C.weight (label j) (label j) (root j + z) = 1

namespace Sliding

variable {L : Disks p q D (ι × ℂ)} (B : Sliding C L)
  (f : ι → ℂ → ℝ) (hf : ∀ i, Continuous (f i))

open Classical in
def part (j : Fin b) (i : ι) (z : ℂ) :=
  if i = B.label j then Radial.zeroForm (L.piece j).radius (z - B.root j) ![1, Complex.I] else 0

def density (i : ι) (z : ℂ) := ∑ j, B.part j i z

theorem part_continuous (j : Fin b) (i : ι) : Continuous (B.part j i) := by
  unfold part
  by_cases h : i = B.label j
  · simp only [h, ↓reduceIte, Radial.zeroForm_coeff (L.piece j).positive]
    exact (((Radial.cutoff (L.piece j).positive).continuous.comp
      ((continuous_id.sub continuous_const).norm.pow 2)).div_const _)
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem continuous (i : ι) : Continuous (B.density i) :=
  continuous_finsetSum _ fun j _ => B.part_continuous j i

theorem read (j : Fin b) :
    C.integral (fun i z => f i z * B.part j i z) =
      (L.piece j).test ((fun w => f w.1 w.2) ∘ L.chart j) := by
  classical
  unfold Cover.integral
  rw [Finset.sum_eq_single (B.label j)]
  · rw [← integral_add_left_eq_self (fun z =>
      C.weight (B.label j) (B.label j) z * (f (B.label j) z * B.part j (B.label j) z))
      (B.root j)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [part, ↓reduceIte, Function.comp_apply, B.chart, add_sub_cancel_left]
    by_cases hz : z ∈ closedBall 0 (L.piece j).radius
    · rw [B.full j z hz, one_mul, mul_comm]
    · rw [mem_closedBall, dist_zero_right, not_le] at hz
      simp only [Radial.zeroForm_outside (L.piece j).positive hz, zero_mul, mul_zero]
  · intro i _ h
    simp [part, h]
  · simp

include hf in
theorem sum :
    C.integral (fun i z => f i z * B.density i z) =
      L.test (fun w => f w.1 w.2) := by
  classical
  unfold Disks.test
  simp_rw [← B.read f]
  unfold Cover.integral
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b)))]
  apply Finset.sum_congr rfl
  intro i _
  simp only [density, Finset.mul_sum]
  rw [integral_finsetSum]
  intro j _
  exact Tests.weight_int (C := C) i ((hf i).mul (B.part_continuous j i))

end Sliding

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
