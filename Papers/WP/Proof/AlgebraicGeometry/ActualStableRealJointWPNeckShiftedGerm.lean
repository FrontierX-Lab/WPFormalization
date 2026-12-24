import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSeparate

/-! Translate the developing disks while preserving compactness of the normalized analytic germ. -/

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

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))


open IsManifold
variable (S : I → SL(2, ℝ))
local notation "germ" a:max j:max => (fun w : ℂ => plane h i (he j) (S j • recenter a w))

theorem shifted_plot (j : I) (a : ℍ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    Plot (germ a j) w := by
  let p := oldPoint (Δ(r j)) ∘ OrbitSurface.projection (Δ(r j))
  let f := (he j).choose.symm ∘ p ∘ fun z => S j • recenter a z
  refine (surface_plot h (F := f) (z := w) ?_).post (pullback.fst pr (v₀(u j)))
  filter_upwards [isOpen_ball.eventually_mem
    (closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hw)] with z hz
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun b : ℍ => S j • b) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ (S j)) (by simp)
  exact (((he j).choose.symm.contMDiff _).of_le (by simp)).comp z
    ((((oldPoint_analytic (Δ(r j))).comp (OrbitSurface.analytic_projection (Δ(r j)))) _).of_le
      (by simp) |>.comp z ((hc _).comp z (recenter_regular a hz)))

include hx hu in
theorem shifted_germ (z : ℍ) :
    ∃ a : ℂ → Point X₀, ∀ᶠ w in 𝓝 0,
      Plot a w ∧ a w ≫ pr = v₀ x ∧
      Converges (fun t : I × ℂ => (germ z t.1) t.2) (L ×ˢ 𝓝 w) (a w) ∧
      ∀ᶠ t in L ×ˢ 𝓝 w, Plot (germ z t.1) t.2 ∧ Brody.Ordinary base ((germ z t.1) t.2) := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  let _ : IsClosedImmersion (v₀ x) := isClosedImmersion_of_comp_eq_id κ₀ _
    ((domains h i).coordinates.ground_eq hx)
  apply compact_disk base κ₀ l h (near_base h i l u hx hu) (fun j => germ z j)
  filter_upwards [near_ground h i l u hx hu] with j hj w hw
  refine ⟨shifted_plot h i u r he S j z hw,?_,plane_base h i (he j) _,plane_ordinary h i (he j) _⟩
  rw [← Category.assoc,plane_base,hj]

theorem shifted_read {z : ℍ} {b : Point X₀} {w : ℂ}
    (ha : Converges (fun t : I × ℂ => (germ z t.1) t.2) (L ×ˢ 𝓝 w) b) :
    Converges (fun j => plane h i (he j) (S j • recenter z w)) L b :=
  ha.along (t := fun j => (j,w)) (tendsto_id.prodMk tendsto_const_nhds)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
