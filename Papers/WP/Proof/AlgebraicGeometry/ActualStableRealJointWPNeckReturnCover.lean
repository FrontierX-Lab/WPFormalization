import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnChart

/-! Return words in a single genuine plumbing chart commute in the marked deck group. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0



open Drop.Thin ComplexEtale.Sheet Metric
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {T : Scheme.{0}} {F : StableMarkedCurveFamily T g n} {s : Point T}
    {R : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n} [Smooth R.prestable.projection]
    {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (e : UniformizedBy h R ρ) {p : Point F.prestable.curve} (M : ModelAt F p)
    (H : Drop.Thin.Over R F s) {V : Set (Point M.W)} {r : ℝ}

local notation "Δ" => linearGroup (BorderedWP.markedImage ρ)
local notation "β" => Deck (Subtype.val R₀)

theorem chart_returns (D : Window M V) (hr : 0 < r) (hf : Filled M V r s)
    (z : ℍ) (B : ℝ) (hw : ∀ w ∈ ball z (B + 1), ∃ v : Point M.W, inside M V r v ∧
      v ≫ M.j = (oldChart h e w).point ≫ H.u) (a b : β)
    (ha : dist z (ρ.val.hom a • z) ≤ B) (hb : dist z (ρ.val.hom b • z) ≤ B) :
    Commute a b := by
  obtain ⟨hg,hi,ho⟩ := annular_chart h e M H D hr hf
  change a * b = b * a
  apply (lift ρ).injective
  rw [map_mul,map_mul]
  refine (annular_returns Δ (d := M.pair.parameter s) hr _ hg hi ho z (B + 1)
    ?_ (lift ρ a) (lift ρ b) ?_ ?_).eq
  · intro w hw'
    obtain ⟨v,hv,he⟩ := hw w hw'
    exact annular_covers h e M H D w hv he
  · change dist ((lift ρ a).val • z) z < B + 1
    rw [lift_smul,dist_comm]
    exact ha.trans_lt (lt_add_one _)
  change dist ((lift ρ b).val • z) z < B + 1
  rw [lift_smul,dist_comm]
  exact hb.trans_lt (lt_add_one _)

theorem chart_near (D : Window M V) (hr : 0 < r) :
    ∀ᶠ v in around M.m, inside M V r v := by
  have h₀ := D.good M.m (here (Q := (· ∈ V)) D.central)
  have hx := h₀.1
  have hy := h₀.2.1
  rw [M.pair.left] at hx
  rw [M.pair.right] at hy
  filter_upwards [D.central,hx.eventually (ball_mem_nhds _ hr),
    hy.eventually (ball_mem_nhds _ hr)] with v hv h₁ h₂
  exact ⟨hv,mem_ball_zero_iff.mp h₁,mem_ball_zero_iff.mp h₂⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
