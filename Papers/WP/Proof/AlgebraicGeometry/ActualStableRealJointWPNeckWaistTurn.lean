import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkedCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffPlane
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMeasuredIntegralCuffAction

/-! The normalized physical twist flow has real time measured in full turns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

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
variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D E : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "I₀" => Fin d₀

def waistTurn (i : I₀) (t : ℝ) (x : X₀) : X₀ :=
  (Moves.exists_unique F i x (t * cuff D i x)).choose

theorem waistTurn_moves (i : I₀) (t : ℝ) (x : X₀) :
    Moves D i x (waistTurn F i t x) (t * cuff D i x) :=
  (Moves.exists_unique F i x _).choose_spec.1

theorem waistTurn_coords (i : I₀) (t : ℝ) (x : X₀) :
    coords F (waistTurn F i t x) = coords F x + (t * cuff D i x) • twist i :=
  (waistTurn_moves F i t x).affine F

theorem waistTurn_chart (i : I₀) (t : ℝ) (x : X₀) :
    (F.chart (waistTurn F i t x)).val = ((F.chart x).val.1,
      fun j => raw F x j + if j = i then t * cuff D i x else 0) := by
  obtain ⟨σ,hσ,he⟩ := waistTurn_moves F i t x
  rw [← he,F.actualTwist _ _ _ _ hσ,rep_class]
  rfl

theorem waistTurn_cuff (i : I₀) (t : ℝ) (x : X₀) (j : I₀) :
    cuff D j (waistTurn F i t x) = cuff D j x := by
  rw [← chart_length F,← chart_length F,waistTurn_chart]

theorem waistTurn_zero (i : I₀) (x : X₀) : waistTurn F i 0 x = x := by
  apply (coords_measurable F).injective
  rw [waistTurn_coords,zero_mul,zero_smul,add_zero]

theorem waistTurn_add (i : I₀) (t u : ℝ) (x : X₀) :
    waistTurn F i (t + u) x = waistTurn F i u (waistTurn F i t x) := by
  apply (coords_measurable F).injective
  rw [waistTurn_coords,waistTurn_coords,waistTurn_coords,waistTurn_cuff,add_mul,add_smul,add_assoc]

theorem waistTurn_commute (i j : I₀) (s t : ℝ) (x : X₀) :
    waistTurn F i s (waistTurn F j t x) = waistTurn F j t (waistTurn F i s x) := by
  apply (coords_measurable F).injective
  simp only [waistTurn_coords,waistTurn_cuff,add_right_comm (coords F x)]

theorem waistTurn_change (B : ClassicalFNCoordinates D L) (i : I₀) (t : ℝ) (x : X₀) :
    waistTurn F i t x = waistTurn B i t x := by
  apply (coords_measurable F).injective
  rw [waistTurn_coords,(waistTurn_moves B i t x).affine F]

theorem waistTurn_speed (i : I₀) (x : X₀) (t : ℝ) :
    HasDerivAt (fun s : ℝ => coords F (waistTurn F i s x)) (cuff D i x • twist i) t := by
  simp_rw [waistTurn_coords,← smul_smul]
  simpa using (((hasDerivAt_id' t).smul_const (cuff D i x • twist i)).const_add (coords F x))

theorem waistTurn_smooth (i : I₀) :
    ContDiff ℝ ∞ (fun p : ℝ × V =>
      p.2 + (p.1 * (split g n p.2).1 i) • twist i) := by
  simp_rw [split_length]
  fun_prop

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
