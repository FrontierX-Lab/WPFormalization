import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyChartBound

/-! Uniform comparison on compact sets disjoint from the special sites. -/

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

open Clutch.Contract Extension Surface.Variation
variable (V₀ : UniformizesCurves hr) (M : SourceMetric hr)

local notation "I₁" => Index (families (stable_succ hr))
local notation "F₁" => forget hr

theorem regular_upper (K : Set (source hr).Orbits) (hk : IsCompact K)
    (ho : Disjoint K (specialSites hr)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (j : I₁) (z : Model d₁) (hz : z ∈ (Q j).coordinates.domain),
      (Q).orbit ⟨j, z, hz⟩ ∈ K →
      Smooth ((Q).curve j z).prestable.projection →
      Real.log (hyperbolicSquare hr V₀ j z) - Real.log (M.normSq j z) ≤ b := by
  classical
  let L := fun b : ℝ => {v : (Q).Orbits | ∀ (j : I₁) (z : Model d₁)
      (hz : z ∈ (Q j).coordinates.domain), (Q).orbit ⟨j,z,hz⟩ = v →
      Smooth ((Q).curve j z).prestable.projection →
      Real.log (hyperbolicSquare hr V₀ j z) - Real.log (M.normSq j z) ≤ b}
  have hc : K ⊆ ⋃ b, interior (L b) := by
    intro u hu
    obtain ⟨⟨l,w,hw⟩,rfl⟩ := (Q).orbit_surjective u
    obtain ⟨b,hb⟩ := regular_chart V₀ M l hw (Set.disjoint_left.mp ho hu)
    refine mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply (Projection.orbit_window l (arrows hr) hw (U := {y |
      Smooth ((Q).curve l y).prestable.projection →
      Real.log (hyperbolicSquare hr V₀ l y) - Real.log (M.normSq l y) ≤ b}) hb).mono
    rintro v ⟨y,hy,hy',he⟩ j z hz he' hs
    obtain ⟨a⟩ := ((Q).orbit_eq ⟨j,z,hz⟩ ⟨l,y,hy'⟩).mp (he'.trans he.symm)
    rw [chart_same M V₀ j l hz hy' a]
    apply hy
    rw [← (Groupoid.inv a).hom_over]
    infer_instance
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨∑ b ∈ t, |b|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro j z hz hu hs
  obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (ht hu)
  have he : |b| ≤ ∑ b ∈ t, |b| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hb
  exact (interior_subset hb' j z hz rfl hs).trans ((le_abs_self b).trans he)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
