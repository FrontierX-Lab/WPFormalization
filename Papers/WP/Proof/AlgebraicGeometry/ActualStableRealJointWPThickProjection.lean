import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickNormalized

/-! Compactness of the full rational source controls the trinion constant. -/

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

include s in
theorem trinion_global :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : I₀) (x : Model d₊) (_ : x ∈ (Q₀ i).coordinates.domain),
      Smooth ((Q₀).curve i x).prestable.projection →
      ∃ (j : I₀) (y : Model d₊) (_ : Smooth ((Q₀).curve j y).prestable.projection),
        Nonempty ((Q₀).curve i x ⟶ (Q₀).curve j y) ∧
        testBound C V₀ ((Q₀).curve j y)
          (Real.exp (Real.log (hyperbolicSquare h V₀ i x) - Real.log (M.normSq i x))) K := by
  classical
  let _ := compact h
  let L := fun b : ℝ => {v : (Q₀).Orbits | ∃ (j : I₀) (y : Model d₊)
      (hy : y ∈ (Q₀ j).coordinates.domain), (Q₀).orbit ⟨j,y,hy⟩ = v ∧
      ∀ (_ : Smooth ((Q₀).curve j y).prestable.projection),
        testBound C V₀ ((Q₀).curve j y)
          (Real.exp (Real.log (hyperbolicSquare h V₀ j y) - Real.log (M.normSq j y))) b}
  have hc : univ ⊆ ⋃ b, interior (L b) := by
    intro u _
    obtain ⟨⟨j,z,hz⟩,rfl⟩ := (Q₀).orbit_surjective u
    obtain ⟨b,_,hb⟩ := chart_trinion V₀ C s M j hz
    refine mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply (Projection.orbit_window j (arrows h) hz (U := {y |
      ∀ (_ : Smooth ((Q₀).curve j y).prestable.projection),
        testBound C V₀ ((Q₀).curve j y)
          (Real.exp (Real.log (hyperbolicSquare h V₀ j y) - Real.log (M.normSq j y))) b}) hb).mono
    rintro v ⟨y,hy,hy',he⟩
    exact ⟨j,y,hy',he,hy⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨∑ b ∈ t, |b|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro i x hx hs
  obtain ⟨b,hb,hb'⟩ := mem_iUnion₂.mp (ht (mem_univ ((Q₀).orbit ⟨i,x,hx⟩)))
  have he : |b| ≤ ∑ b ∈ t, |b| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hb
  obtain ⟨j,y,hy,ha,hq⟩ := interior_subset hb'
  obtain ⟨a⟩ := ((Q₀).orbit_eq ⟨i,x,hx⟩ ⟨j,y,hy⟩).mp ha.symm
  have hy' : Smooth ((Q₀).curve j y).prestable.projection := by
    rw [← (Groupoid.inv a).hom_over]
    infer_instance
  refine ⟨j,y,hy',⟨a⟩,?_⟩
  rw [chart_same M V₀ i j hx hy a]
  obtain ⟨w,v,hw,hv,h₀,h₁⟩ := hq hy'
  refine ⟨w,v,hw,hv,h₀,?_⟩
  intro Z f hf hf₀ hf'
  exact (h₁ Z f hf hf₀ hf').trans (mul_le_mul_of_nonneg_right
    ((le_abs_self b).trans he) (Complex.normSq_nonneg _))

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
