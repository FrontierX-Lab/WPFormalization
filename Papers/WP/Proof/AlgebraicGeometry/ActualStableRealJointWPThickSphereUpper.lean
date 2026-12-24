import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSphereUpperChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickGlobal

/-! The upper estimate is uniform over the active curvature support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

open Clutch.Contract Extension

local notation "Pₙ" => domains h
local notation "Fₙ" => forget h
variable (hf : FlatAtSites h (specialSites h) M)

include hf in
theorem sphere_upper_active :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (j : I₀) (z : Model d₊) (hz : z ∈ (Q₀ j).coordinates.domain),
      (Q₀).orbit ⟨j, z, hz⟩ ∈ activeCurvature h M →
      Smooth ((Q₀).curve j z).prestable.projection →
      Real.log (hyperbolicSquare h V₀ j z) - Real.log (M.normSq j z) ≤ b := by
  classical
  obtain ⟨C,hC,⟨s⟩⟩ := trinion_source
  let L := fun b : ℝ => {v : (Q₀).Orbits | ∀ (j : I₀) (z : Model d₊)
      (hz : z ∈ (Q₀ j).coordinates.domain), (Q₀).orbit ⟨j,z,hz⟩ = v →
      Smooth ((Q₀).curve j z).prestable.projection →
      Real.log (hyperbolicSquare h V₀ j z) - Real.log (M.normSq j z) ≤ b}
  have hc : activeCurvature h M ⊆ ⋃ b, interior (L b) := by
    intro u hu
    obtain ⟨⟨l,w,hw⟩,rfl⟩ := (Q₀).orbit_surjective u
    obtain ⟨b,hb⟩ := sphere_upper_chart V₀ C s M hf l hw hu
    refine mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply (Projection.orbit_window l (arrows h) hw (U := {y |
      Smooth ((Q₀).curve l y).prestable.projection →
      Real.log (hyperbolicSquare h V₀ l y) - Real.log (M.normSq l y) ≤ b}) hb).mono
    rintro v ⟨y,hy,hy',he⟩ j z hz he' hs
    obtain ⟨a⟩ := ((Q₀).orbit_eq ⟨j,z,hz⟩ ⟨l,y,hy'⟩).mp (he'.trans he.symm)
    rw [chart_same M V₀ j l hz hy' a]
    apply hy
    rw [← (Groupoid.inv a).hom_over]
    infer_instance
  obtain ⟨t,ht⟩ := (active_compact h M).elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨∑ b ∈ t, |b|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro j z hz hu hs
  obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (ht hu)
  have he : |b| ≤ ∑ b ∈ t, |b| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hb
  exact (interior_subset hb' j z hz rfl hs).trans ((le_abs_self b).trans he)

include hf in
theorem sphere_active_ratio :
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ {C : StableMarkedCurveFamily k₀ 0 n}
        [Smooth C.prestable.projection] (D : Patch (forget h) C) {z : ℂ},
        z ∈ ball (0 : ℂ) D.disk.r → (∀ j, D.disk.point z ≠ C.prestable.marks j) →
        (Q₀).orbit ⟨D.i, D.a z, D.lands z⟩ ∈ activeCurvature h M →
        |fibreRatio M D V₀ z| ≤ b := by
  obtain ⟨b,hb,hb'⟩ := sphere_upper_active V₀ M hf
  obtain ⟨c,_,hc⟩ := ratio_lower M V₀
  refine ⟨max b c,hb.trans (le_max_left _ _),?_⟩
  intro C _ D z hz ho hu
  have hs := (patch_valid D hz ho).2
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  exact abs_le.mpr ⟨(neg_le_neg (le_max_right b c)).trans (hc D hz ho),
    (hb' _ _ (D.lands z) hu hs).trans (le_max_left _ _)⟩

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
