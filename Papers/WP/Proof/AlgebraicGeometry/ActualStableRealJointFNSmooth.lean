import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNUniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothBase
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionImmersion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSource

/-! The open smooth locus inside every chart carries all of its weight up to null sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces Forget SmoothingDensity WP.Geometry.Prestable

def smoothOpen (i : Index (families hr)) : Set V :=
  {z | complexify _ z ∈ (domains hr i).coordinates.domain ∧
    Smooth ((domains hr).curve i (complexify _ z)).prestable.projection}

theorem smooth_open (i : Index (families hr)) : IsOpen (smoothOpen hr i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hs⟩
  let C := (domains hr i).coordinates
  let F := ((domains hr).family i).family
  let U := good F
  let _ := (domains hr i).affine
  let z := C.point (complexify _ x)
  have hm : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact Submersion.good_of_smooth F z hs
  let y := IsOpenImmersion.lift U.ι z hm
  have hy : z ≫ 𝟙 _ = y ≫ U.ι ≫ 𝟙 _ := by
    rw [Category.comp_id,Category.comp_id,IsOpenImmersion.lift_fac]
  obtain ⟨T,_,l,r,b,hl,_,hb⟩ := Forget.Fibre.Position.immersed_lift (𝟙 _) (𝟙 _) U.ι
    (C.analytic _ hx) (Eventually.of_forall fun w => ⟨C.point w,rfl⟩) y hy
  rw [Category.comp_id,Category.comp_id] at hl
  have hc := (complexify (WP.dimension g n)).continuous.continuousAt (x := x)
  filter_upwards [hc.eventually hb,hc.eventually (C.isOpen.eventually_mem hx)] with w hw hw'
  refine ⟨hw',?_⟩
  have he : (b (complexify _ w) ≫ r) ≫ U.ι = C.point (complexify _ w) := by
    rw [Category.assoc,← hl,hw]
  let a := (Tail.stage F U.ι _ _ he).inv
  let _ := good_smooth F
  change Smooth (cartesianStableFamily F (C.point (complexify _ w))).prestable.projection
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ pullback.snd (cartesianStableFamily F U.ι).prestable.projection _)
  infer_instance

def smoothPart (u : Pieces.Cutoff (domains hr)) := u.realSupport ∩ smoothOpen hr u.target

theorem smooth_measurable (u : Pieces.Cutoff (domains hr)) : MeasurableSet (smoothPart hr u) :=
  u.compactReal.measurableSet.inter (smooth_open hr _).measurableSet

theorem smooth_full (u : Pieces.Cutoff (domains hr)) :
    ∀ᵐ y : V, y ∈ u.realSupport → y ∈ smoothPart hr u := by
  filter_upwards [Drop.ae_curve hr u.target] with y hy h
  exact ⟨h,u.inside h,hy (u.inside h)⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
