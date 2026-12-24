import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedCoordinates

/-! Coordinates on the three actual affine patches, removing the parameter one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "axis" => lineStructureMorphism ℂ
local notation "model" => globalFourMarkedStableFamily ℂ
local notation "X" => projectiveLine ℂ

open OriginalMarkedCartier
local notation "A" => Spec (CommRingCat.of (markedBaseRing ℂ))
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "baseMap" => Spec.map (CommRingCat.ofHom
  (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))

def locus : Set (Model 1) := {x | x 0 ≠ 1}

theorem locus_open : IsOpen locus :=
  isOpen_ne_fun (continuous_apply (0 : Fin 1)) continuous_const

theorem origin : (0 : Model 1) ∈ locus := zero_ne_one

theorem lift_point (x : Model 1) (h : x ∈ locus) :
    ∃ u : Point (A), u ≫ baseMap = OneMarked.atPoint x := by
  let r := Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0)
  have hv : IsUnit (r (Polynomial.X - 1 : Polynomial ℂ)) := by
    change x 0 ≠ 1 at h
    simpa [r, isUnit_iff_ne_zero, sub_ne_zero] using h
  let q : markedBaseRing ℂ →+* ℂ :=
    IsLocalization.Away.lift (Polynomial.X - 1 : Polynomial ℂ) hv
  refine ⟨Spec.map (CommRingCat.ofHom q), ?_⟩
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact IsLocalization.Away.lift_eq _ hv a

open Classical in
def point (x : Model 1) : Point (A) :=
  if h : x ∈ locus then (lift_point x h).choose else (lift_point 0 origin).choose

theorem point_over (x : Model 1) (h : x ∈ locus) :
    point x ≫ baseMap = OneMarked.atPoint x := by
  rw [point,dite_eq_left h]
  exact (lift_point x h).choose_spec

theorem open_base : IsOpenImmersion (baseMap) := by
  rw [← markedBaseIso_inv_base]
  infer_instance

theorem point_analytic (x : Model 1) (h : x ∈ locus) : AnalyticPoints point x := by
  let _ := open_base
  obtain ⟨v, hv⟩ := affine_lift (baseMap) (OneMarked.atPoint_analytic x) (point_over x h)
  have he : point =ᶠ[𝓝 x] v := by
    filter_upwards [locus_open.mem_nhds h,hv.projects] with y hy he
    exact (cancel_mono (baseMap)).mp ((point_over y hy).trans he.symm)
  unfold AnalyticPoints RegularNear
  filter_upwards [hv.analytic, eventually_eventually_nhds.mpr he] with y hy he'
  intro r
  apply (hy r).congr
  filter_upwards [he'] with z hz
  rw [hz]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
