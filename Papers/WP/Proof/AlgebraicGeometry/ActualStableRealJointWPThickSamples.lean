import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPointContinuity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickSeparating

/-! Continuity of the old and moving points projected to a trinion. -/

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

open Clutch.Contract
variable {d e : ℕ} {ι κ : Type} {Y₀ : ι → Family 0 n} {Z : κ → Family 0 (n + 1)}
    {P : Pieces Y₀ d} {Q₁ : Pieces Z e}
    (F : Projection (stableSystem h) Q₁ P) (j : Index Z)

local notation "A₀" => Pieces.family P (Projection.onIndex F j)
local notation "H₀" => StableMarkedFamilyOver.family (A₀)
local notation "base" => FramedChart.coordinates (P (Projection.onIndex F j))
local notation "X₀" y:max => LocalChart.point (base) (Projection.onChart F j y)
local notation "ρ" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable (H₀))
local notation "m₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (H₀))
local notation "b₀" => StableMarkedFamilyOver.ground (A₀)


set_option maxHeartbeats 500000 in
-- Compare all the sections of a single chart simultaneously.
theorem trinion_samples {x : Model e} (hx : x ∈ (Q₁ j).coordinates.domain)
    (q : (P.family (F.onIndex j)).family.prestable.curve ⟶ C.prestable.curve)
    (hq : q ≫ C.prestable.projection = (ρ) ≫ (b₀)) :
    ∃ (f : Model e → Surface h₃ C) (a : Fin n → Model e → Surface h₃ C),
      ContinuousAt f x ∧ (∀ i, ContinuousAt (a i) x) ∧
      ∀ᶠ y in 𝓝 x, (∀ i, (a i y).point = (X₀ y) ≫ (m₀) i ≫ q) ∧
        ∀ hy : y ∈ (Q₁ j).coordinates.domain, (f y).point =
          (F.fixed j hy (𝟙 _)).point ≫ pullback.fst (ρ) (X₀ y) ≫ q := by
  let L := (F j).chart.span
  have hu := (F j).regular x hx
  have hp : ∀ᶠ y in 𝓝 x, (F j).point y ≫ L.right ≫ (b₀) = 𝟙 k₀ := by
    filter_upwards [(Q₁ j).coordinates.isOpen.mem_nhds hx] with y hy
    rw [← Category.assoc,(F j).right y hy]
    exact (base).ground_eq (F.mapsChart j hy)
  obtain ⟨f,hf,hf'⟩ := point_continuity C (F.position j ≫ q) hu (by
    filter_upwards [hp] with y hy
    rw [Category.assoc _ q,hq,← Category.assoc (F.position j) (ρ),F.position_base]
    exact hy)
  have hm (i : Fin n) : ∃ a : Model e → Surface h₃ C, ContinuousAt a x ∧
      ∀ᶠ y in 𝓝 x, (a y).point = (F j).point y ≫ L.right ≫ (m₀) i ≫ q := by
    refine point_continuity C _ hu ?_
    filter_upwards [hp] with y hy
    rw [Category.assoc L.right,Category.assoc _ q,hq,← Category.assoc ((m₀) i) (ρ),
      (H₀).prestable.section_eq,Category.id_comp]
    exact hy
  choose a ha ha' using hm
  refine ⟨f,a,hf,ha,?_⟩
  filter_upwards [hf',eventually_all.mpr ha',(Q₁ j).coordinates.isOpen.mem_nhds hx]
    with y hy ht hw
  refine ⟨fun i => ?_,fun hv => ?_⟩
  · rw [ht i,← Category.assoc ((F j).point _),(F j).right y hw]
    rfl
  have he := F.fixed_position j hv (𝟙 _)
  change (F.fixed j hv (𝟙 _)).point ≫ 𝟙 _ ≫ pullback.fst (ρ) (X₀ y) = _ at he
  rw [Category.id_comp] at he
  rw [hy,← Category.assoc _ (pullback.fst _ _),he,Category.assoc]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
