import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCusp

/-! Projecting the complete uniformization into the algebraic family. -/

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
variable {y : RealModel (WP.dimension g n)}
    {r : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    [Smooth ((domains h).curve i (complexify (WP.dimension g n) y)).prestable.projection]
    (e : UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) y)) r)

def whole (x : CompleteSurface (BorderedWP.markedImage r)) : Point X₀ :=
  (e.choose.symm x).point ≫ pullback.fst pr (v₀ y)

theorem whole_limit (x : CompleteSurface (BorderedWP.markedImage r)) :
    Converges (whole h i e) (𝓝 x) (whole h i e x) :=
  (surface_limit h (e.choose.symm x) (pullback.fst pr (v₀ y))).along
    (e.choose.symm.continuous.tendsto x)

theorem whole_base (x : CompleteSurface (BorderedWP.markedImage r)) :
    whole h i e x ≫ pr = v₀ y := by
  have ha : (e.choose.symm x).point ≫ pullback.snd pr (v₀ y) = 𝟙 _ := (e.choose.symm x).ground
  unfold whole
  rw [Category.assoc,pullback.condition,← Category.assoc,ha,Category.id_comp]

theorem whole_mark (t : Fin n) : whole h i e (markedCentre r t) = v₀ y ≫ marks t := by
  unfold whole
  rw [← e.choose_spec t,e.choose.symm_apply_apply]
  exact pullback.lift_fst _ _ _

theorem plane_base (z : ℍ) : plane h i e z ≫ pr = v₀ y := whole_base h i e _

theorem plane_ordinary (z : ℍ) : Brody.Ordinary base (plane h i e z) := by
  unfold Brody.Ordinary
  have he := congrArg (fun b => Smooth (pullback.snd pr b)) (plane_base h i e z)
  refine ⟨he.mpr (inferInstanceAs (Smooth (Y₀ y).prestable.projection)),fun t ht => ?_⟩
  rw [plane_base,← whole_mark h i e t] at ht
  have inj : Function.Injective (whole h i e) := by
    intro x w hx
    apply e.choose.symm.injective
    apply Surface.ext
    apply pullback.hom_ext
    · exact hx
    · exact (e.choose.symm x).ground.trans (e.choose.symm w).ground.symm
  exact Sum.inl_ne_inr (inj ht)

theorem plane_surj (o : ℍ) (a : Point X₀) (ha : a ≫ pr = v₀ y)
    (hm : ∀ t, a ≠ v₀ y ≫ marks t) :
    ∃ z ∈ dirichletCell (Δ r) o, plane h i e z = a := by
  let b : Point (Y₀ y).prestable.curve := pullback.lift a (𝟙 k₀)
    (show a ≫ pr = (𝟙 k₀) ≫ v₀ y by rw [ha,Category.id_comp])
  let c : Surface h (Y₀ y) := ⟨b,pullback.lift_snd _ _ _⟩
  have hc : whole h i e (e.choose c) = a := by
    unfold whole
    rw [e.choose.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  obtain ⟨q,hq⟩ := (ordinary_iff r (p := e.choose c)).mpr (fun t ht =>
    hm t ((hc.symm.trans (congrArg (whole h i e) ht)).trans (whole_mark h i e t)))
  obtain ⟨z,hz,hz'⟩ := projection_dirichletCell_surjective (Δ r) o q
  exact ⟨z,hz,(congrArg (fun t => whole h i e (oldPoint (Δ r) t)) hz').trans
    ((congrArg (whole h i e) hq).trans hc)⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
