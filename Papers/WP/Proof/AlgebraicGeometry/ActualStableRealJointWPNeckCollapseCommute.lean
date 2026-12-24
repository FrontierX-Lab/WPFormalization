import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnCover

/-! All bounded deck returns eventually lie over the same plumbing window. -/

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


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


open Drop.Thin ComplexEtale.Sheet
attribute [local instance] Sheet.ModelAt.affine Sheet.ModelAt.immersion
local notation "β" => Deck (Subtype.val R₀)

include hx hu in
theorem special_window (z : I → ℍ) {p : Point X₀}
    (hp : p O ∉ (pr).smoothLocus ∨ ∃ k, p = v₀ x ≫ (marks) k)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (M : ModelAt (base) p) {V : Set (Point M.W)} (D : Window M V) {d : ℝ} (hd : 0 < d)
    (B : ℝ) : ∀ᶠ j in L, ∀ w ∈ ball (z j) B, ∃ v : Point M.W, inside M V d v ∧
      v ≫ M.j = plane h i (he j) w := by
  by_contra hn
  have h₀ := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  push Not at h₀
  choose! w hw hw' using (show ∀ j, (j ∈ {j | ∃ w ∈ ball (z j) B,
      ∀ v : Point M.W, inside M V d v → v ≫ M.j ≠ plane h i (he j) w}) →
      ∃ w ∈ ball (z j) B, ∀ v : Point M.W, inside M V d v → v ≫ M.j ≠ plane h i (he j) w
    from fun _ hj => hj)
  have hb : ∀ᶠ j in L, dist (z j) (w j) ≤ B := h₀.mono fun j hj =>
    (dist_comm _ _).trans_le (mem_ball.mp (hw j hj)).le
  have hi : Converges (fun j => plane h i (he j) (w j)) L p := by
    rcases hp with hp|⟨k,hp⟩
    · exact node_spread h i l u hx hu r he hp hc hb
    exact mark_spread h i l u hx hu r he k hp hc hb
  obtain ⟨v,hv,he'⟩ := hi.lift M.j M.center
  obtain ⟨j,hj,h₁,h₂⟩ := (h₀.and
    (((Sheet.tendsto_around.mpr hv).eventually (chart_near M D hd)).and he')).exists
  exact hw' j hj (v j) h₁ h₂

include hx hu in
theorem collapse_commute (z : I → ℍ) {p : Point X₀}
    (hp : p O ∉ (pr).smoothLocus ∨ ∃ k, p = v₀ x ≫ (marks) k)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (B : ℝ) : ∀ᶠ j in L, ∀ a b : β,
      dist (z j) ((r j).val.hom a • z j) ≤ B →
      dist (z j) ((r j).val.hom b • z j) ≤ B → Commute a b := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  have hu' := (c₀).continuous.continuousAt.tendsto.comp hu
  have hv : PointLimit (fun j => v₀ (u j)) L (v₀ x) :=
    fun q =>
      (((domains h i).coordinates.analytic _ hx).self_of_nhds q).continuousAt.tendsto.comp hu'
  have he' : p ≫ pr = v₀ x := by
    have hb := hc.post (pr)
    apply eval_injective
    apply RingHom.ext
    intro q
    exact tendsto_nhds_unique ((hb q).congr' (Eventually.of_forall fun j =>
      congrArg (fun t => complexPointEval t q) (plane_base h i (he j) (z j)))) (hv q)
  obtain ⟨M⟩ : Nonempty (ModelAt (base) p) := special_model (base) (v₀ x) ⟨p,he',hp⟩
  obtain ⟨V,D,_⟩ := window M (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨d,hd,hf⟩ := filled M V D
  rw [← Category.assoc,M.center,he'] at hf
  filter_upwards [(Sheet.tendsto_around.mpr hv).eventually hf,
    special_window h i l u hx hu r he z hp hc M D hd (B + 1)] with j hj hw
  let H : Drop.Thin.Over (Y₀(u j)) (base) (v₀(u j)) :=
    ⟨pullback.fst (pr) (v₀(u j)),IsPullback.of_hasPullback _ _,
      fun _ => pullback.lift_fst _ _ _⟩
  exact chart_returns h (he j) M H D hd hj (z j) B hw

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
