import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSingular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinWindow

/-! The entire short loop lies in a prescribed plumbing window of the limiting node. -/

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
local notation "F" j:max => (plane h i (he j))


local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))


open Sheet
attribute [local instance] Sheet.ModelAt.affine Sheet.ModelAt.immersion

include hx hu in
theorem short_window (z : I → ℍ) (p : Point X₀) (hp : p O ∉ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (M : ModelAt base p) {U : Set (Point M.W)} (hU : U ∈ around M.m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ᶠ j in L, M.pair.parameter (v₀ (u j)) ≠ 0 ∧
      ∀ w ∈ ball (z j) δ, ∃ y ∈ U, y ≫ M.j = plane h i (he j) w ∧
        M.pair.X y * M.pair.Y y = M.pair.parameter (v₀ (u j)) ∧
        ‖M.pair.X y‖ < ε ∧ ‖M.pair.Y y‖ < ε := by
  let _ := (domains h i).affine
  have hu' := (c₀).continuous.continuousAt.tendsto.comp hu
  have hv : PointLimit (fun j => v₀ (u j)) L (v₀ x) :=
    fun q =>
      (((domains h i).coordinates.analytic _ hx).self_of_nhds q).continuousAt.tendsto.comp hu'
  have h₀ : M.m ≫ M.j ≫ pr = v₀ x := by
    rw [← Category.assoc, M.center]
    have hb := hc.post (pr)
    apply eval_injective
    apply RingHom.ext
    intro q
    exact tendsto_nhds_unique ((hb q).congr' (Eventually.of_forall fun j =>
      congrArg (fun t => complexPointEval t q) (plane_base h i (he j) (z j)))) (hv q)
  have hn : M.j (M.m O) ∉ (pr).smoothLocus := by
    rwa [← Scheme.Hom.comp_apply,M.center]
  have h' := M.pair.regular
  have hh := away_marks base M.j M.m hn
  obtain ⟨b,hb,H⟩ := M.pair.image _ (h'.and hh)
  rw [h₀] at H
  have ht : ∀ᶠ j in L, M.pair.parameter (v₀ (u j)) ≠ 0 := by
    filter_upwards [(tendsto_around.mpr hv).eventually H] with j hj hq
    obtain ⟨w,hw,hw',hx',_⟩ := hj 0 0 (by simpa using hb) (by simpa using hb)
      ((zero_mul _).trans hq.symm) (fun _ => rfl)
    obtain ⟨h₁,h₂⟩ := hw
    have h₃ := h₁.2.2.2.2.2
    rw [hw'] at h₃
    exact h₂ ((h₃ (inferInstanceAs (Smooth (Y₀(u j)).prestable.projection)) hq).2 hx')
  obtain ⟨q,hq⟩ := plane_near h i l u hx hu r he z
  have heq : q = p := (centre_limit h i l u r he hq).unique pr hc
  subst q
  obtain ⟨a,ha,ha'⟩ := hq.lift M.j M.center
  have hxy := here h'
  have h₁ := hxy.1
  have h₂ := hxy.2.1
  rw [M.pair.left] at h₁
  rw [M.pair.right] at h₂
  have hW := (tendsto_around.mpr ha).eventually
    ((show ∀ᶠ y in around M.m, y ∈ U from hU).and (h'.and
      ((h₁.eventually (ball_mem_nhds _ hε)).and (h₂.eventually (ball_mem_nhds _ hε)))))
  obtain ⟨δ,hd,hs⟩ := sparse_ball L z _ (hW.and ha')
  refine ⟨δ,hd,?_⟩
  filter_upwards [ht,hs] with j hj hs'
  refine ⟨hj,fun w hw => ?_⟩
  obtain ⟨⟨hu',hd',hx',hy'⟩,hg⟩ := hs' w hw
  refine ⟨a (j,w),hu',hg,?_,by simpa only [mem_ball,dist_zero_right] using hx',
    by simpa only [mem_ball,dist_zero_right] using hy'⟩
  have hm := hd'.2.2.2.1
  change a (j,w) ≫ M.j = plane h i (he j) w at hg
  rw [← Category.assoc,hg,plane_base] at hm
  exact hm


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
