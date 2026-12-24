import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCompare

/-! A global lower bound for the logarithmic ratio in all genera. -/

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


theorem square_global :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (j : J₁) (z : Model d₁), z ∈ (Q j).coordinates.domain →
      Smooth ((Q).curve j z).prestable.projection →
      -b ≤ Real.log (hyperbolicSquare hr U j z) - Real.log (μ.normSq j z) := by
  classical
  let _ := compact hr
  let L := fun b : ℝ => {v : (Q).Orbits | ∀ (j : J₁) (z : Model d₁)
      (hz : z ∈ (Q j).coordinates.domain), (Q).orbit ⟨j,z,hz⟩ = v →
      Smooth ((Q).curve j z).prestable.projection →
      b ≤ Real.log (hyperbolicSquare hr U j z) - Real.log (μ.normSq j z)}
  have hc : univ ⊆ ⋃ b, interior (L b) := by
    intro u _
    obtain ⟨⟨l,w,hw⟩,rfl⟩ := (Q).orbit_surjective u
    obtain ⟨b,hb⟩ := chart_bound μ U l hw
    refine mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply (Projection.orbit_window l (arrows hr) hw (U := {y |
      Smooth ((Q).curve l y).prestable.projection →
      b ≤ Real.log (hyperbolicSquare hr U l y) - Real.log (μ.normSq l y)}) hb).mono
    rintro v ⟨y,hy,hy',he⟩ j z hz he' hs
    obtain ⟨a⟩ := ((Q).orbit_eq ⟨j,z,hz⟩ ⟨l,y,hy'⟩).mp (he'.trans he.symm)
    rw [chart_same μ U j l hz hy' a]
    apply hy
    rw [← (Groupoid.inv a).hom_over]
    infer_instance
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨∑ b ∈ t, |b|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro j z hz hs
  obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (ht (mem_univ ((Q).orbit ⟨j,z,hz⟩)))
  have he : |b| ≤ ∑ b ∈ t, |b| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hb
  exact (neg_le.mpr ((neg_le_abs b).trans he)).trans (interior_subset hb' j z hz rfl hs)

theorem ratio_lower :
    ∃ b : ℝ, 0 ≤ b ∧
      ∀ {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
        [Smooth C.prestable.projection] (D : Patch (forget hr) C) {z : ℂ},
        z ∈ Metric.ball (0 : ℂ) D.disk.r → (∀ j, D.disk.point z ≠ C.prestable.marks j) →
        -b ≤ fibreRatio μ D U z := by
  obtain ⟨b,hb,h⟩ := square_global μ U
  refine ⟨b,hb,?_⟩
  intro C _ D z hz ho
  have hs := (patch_valid D hz ho).2
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs
  exact h _ _ (D.lands z) hs

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
