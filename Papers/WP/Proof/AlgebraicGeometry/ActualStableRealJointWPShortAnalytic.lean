import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortComplement

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


open _root_.AlgebraicGeometry CategoryTheory Physical Surface
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.Geometry.Cohomology WP.V5.Local.Statements
open scoped Manifold ContDiff
local notation "S₁" => Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)
local notation "c₁" => complexify (WP.dimension g (n + 1))


open Set MeasureTheory Physical.Surgery WP.V5.BoundaryRelabelProposal
open scoped ENNReal
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
    {t : Fin n}

variable (hs : 2 < 2 * g + (n + 1))
local notation "Z" => (0 : Fin (n + 1) → ℝ)
local notation "U" => (fun x => Function.update Z 0 x)


local notation "S₂" =>
  Leading.Fixed.mk g (n + 1 + 1) (Collision.stable_succ hs) 0 (fun _ => le_rfl)

open WP.Analysis.DifferentialPolynomials Filter
open scoped _root_.Topology
local notation "N" => WP.boundaryVolumeModel topologicalPsiTheory

theorem analytic_values (g : ℕ) (F : ℝ → Fin n → ℝ) (x : ℝ)
    (h : ∀ i, AnalyticAt ℝ (fun t => F t i) x) :
    AnalyticAt ℝ (fun t => boundaryValue g n (F t)) x ∧
      AnalyticAt ℝ (fun t => (N) g n (F t)) x := by
  unfold boundaryValue WP.boundaryVolumeModel
  constructor <;>
    refine Finset.analyticAt_fun_sum _ fun d _ => analyticAt_const.mul ?_ <;>
    refine Finset.analyticAt_fun_prod _ fun i _ => AnalyticAt.div_const ?_ <;>
    exact (h i).pow _

theorem analytic_opened (g : ℕ) :
    AnalyticOnNhd ℝ (fun t => boundaryValue g (n + 1) ((U) t)) univ ∧
      AnalyticOnNhd ℝ (fun t => (N) g (n + 1) ((U) t)) univ := by
  have ha (x : ℝ) (i : Fin (n + 1)) : AnalyticAt ℝ (fun t => (U) t i) x := by
    by_cases hi : i = 0
    · subst i
      simp only [Function.update_self]
      exact analyticAt_id
    · simp only [Function.update_of_ne hi]
      exact analyticAt_const
  exact ⟨fun x _ => (analytic_values g (U) x (ha x)).1,
    fun x _ => (analytic_values g (U) x (ha x)).2⟩

include hs in
theorem numeric (x : ℝ) (hx : 0 ≤ x) :
    (actualWPModuliMeasure g (n + 1) ((U) x) univ).toReal = (N) g (n + 1) ((U) x) := by
  apply Cutting.Numerical.volume _ (Nat.succ_pos _) hs
  intro j
  by_cases hj : j = 0
  · simpa [hj] using hx
  · simp [hj]

theorem exact_cut (i : Fin (n + 1)) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ bound) :
    outside hs i R = boundaryValue g (n + 1 + 1) 0 -
      ∫ x in (0 : ℝ)..R, x * (N) g (n + 1) ((U) x) := by
  rw [complementary hs i hr' hl hh]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr'.le]
  exact fun x hx => congrArg (x * ·) (numeric hs x hx.1)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
