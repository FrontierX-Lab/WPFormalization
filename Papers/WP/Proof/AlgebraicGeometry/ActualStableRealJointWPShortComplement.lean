import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortInterval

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

theorem cusp_value :
    ((S₁).ν univ).toReal = boundaryValue g (n + 1) 0 := by
  rw [measure_volume,(Physical.actual_cusp_volume h₁).2]
  unfold boundaryValue
  rw [← WP.External.physical_shifted_class_integral_eq_boundary_polynomial _ h₁]
  simp

def outside (i : Fin (n + 1)) (R : ℝ) : ℝ :=
  ((S₂).ν {q | R ^ 2 / 2 ≤ pairMoment 0 i.succ q}).toReal

theorem complementary (i : Fin (n + 1)) {R : ℝ} (hr' : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ bound) :
    outside hs i R = boundaryValue g (n + 1 + 1) 0 -
      ∫ x in (0 : ℝ)..R, x * (actualWPModuliMeasure g (n + 1) ((U) x) univ).toReal := by
  have hm : MeasurableSet {q : (S₂).Q | pairMoment 0 i.succ q < R ^ 2 / 2} :=
    measurableSet_lt (measurable_pairMoment _ _) measurable_const
  have hf : (S₂).ν univ ≠ ⊤ := by
    rw [measure_volume]
    exact actualWPModuliMeasure_finite _ _ _ (S₂).hs (S₂).hp
  have hc : {q : (S₂).Q | R ^ 2 / 2 ≤ pairMoment 0 i.succ q} =
      {q : (S₂).Q | pairMoment 0 i.succ q < R ^ 2 / 2}ᶜ := by ext; simp
  rw [outside,hc,measure_compl hm (ne_top_of_le_ne_top hf (measure_mono (subset_univ _))),
    ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) hf,cusp_value hs,
    interval hs i hr' hl hh]

theorem zero_opened : Drop.openedLengths 0 (Z) = 0 := by
  ext j
  cases j using Fin.cases <;> simp [Drop.openedLengths]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
