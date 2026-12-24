import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnAtlas

/-! Smooth transverse cutoffs with a free normalized twist coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ
variable (A : Phase h p q)

def turnCost (i : I₀) (l r : L₀) : ℝ :=
  ∑ j, (l j + (l j)⁻¹ + if j = i then 0 else (r j)^2)

def turnRest (i : I₀) (m : ℕ) (l r : L₀) : ℝ :=
  (m : ℝ) * Real.smoothTransition (m - turnCost i l r) *
    Real.smoothTransition (m * (turnRadius - l i))

def rest (x : X₀) : ℝ :=
  turnRest A.j A.level (fun i => cuff A.D i x) (raw (intrinsicFN A.F) x)

theorem rest_nonneg (x : X₀) : 0 ≤ rest h A x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)

theorem rest_short (x : X₀) (hx : rest h A x ≠ 0) : cuff A.D A.j x < turnRadius := by
  by_contra! hc
  unfold rest turnRest at hx
  apply hx
  rw [Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg A.level) (sub_nonpos.mpr hc)),mul_zero]

theorem rest_shift (x : X₀) (t : ℝ) :
    rest h A (waistTurn A.F A.j t x) = rest h A x := by
  unfold rest turnRest turnCost
  simp only [waistTurn_cuff]
  rw [waistTurn_change A.F (intrinsicFN A.F)]
  congr 4
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : j = A.j
  · rw [ite_eq_left he,ite_eq_left he]
  simp only [raw,waistTurn_chart,ite_eq_right he,add_zero]

theorem rest_invariant (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (x : X₀) (t : ℝ) :
    rest h A (pairTurn h p q t x) = rest h A x := by
  have haux (y : X₀) (s : ℝ) (hy : rest h A y ≠ 0) :
      rest h A (pairTurn h p q s y) = rest h A y := by
    rw [pairTurn_eq h hs A.F A.based y (rest_short h A y hy),rest_shift]
  by_cases hx : rest h A x = 0
  · by_cases hz : rest h A (pairTurn h p q t x) = 0
    · exact hz.trans hx.symm
    have hw := haux _ (-t) hz
    rw [← pairTurn_add h hs hp,add_neg_cancel,pairTurn_zero h hs hp] at hw
    exact hw.symm
  exact haux _ _ hx

theorem turnRest_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {n' : WithTop ℕ∞} (hn : n' ≤ ∞) (i : I₀) (m : ℕ)
    {l r : E → L₀} (hl : ∀ j, ContDiffAt ℝ n' (fun z => l z j) x)
    (hr : ∀ j, ContDiffAt ℝ n' (fun z => r z j) x) (hp : ∀ j, 0 < l x j) :
    ContDiffAt ℝ n' (fun z => turnRest i m (l z) (r z)) x := by
  have hc : ContDiffAt ℝ n' (fun z => turnCost i (l z) (r z)) x := by
    refine ContDiffAt.sum ?_
    intro j _
    refine ((hl j).add ((hl j).inv (hp j).ne')).add ?_
    split <;> [exact contDiffAt_const; exact (hr j).pow 2]
  have hd := (Real.smoothTransition.contDiff.of_le hn)
  exact (contDiffAt_const.mul (hd.contDiffAt.comp x (contDiffAt_const.sub hc))).mul
    (hd.contDiffAt.comp x (contDiffAt_const.mul (contDiffAt_const.sub (hl i))))

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
