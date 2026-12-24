import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPatch

/-! Uniform estimate by the logarithmic derivatives of pair coordinates. -/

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


include s in
theorem pair_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : StableMarkedCurveFamily k₀ 0 n)
      [Smooth R.prestable.projection] (D : Patch (forget h) R)
      {z : ℂ}, z ∈ ball (0 : ℂ) D.disk.r →
      (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      ∃ a b : Fin n, a ≠ b ∧
        ∀ E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C,
          E (Surface.marked h a) = loc h₃ C false 0 →
          E (Surface.marked h b) = loc h₃ C true 0 →
          Real.exp (fibreRatio M D V₀ z) * Real.exp (hyperbolicLog h V₀ D.disk z) ≤
            K * (Complex.normSq (deriv (flatRead C R E D.disk) z) /
              Complex.normSq (flatRead C R E D.disk z)) := by
  obtain ⟨K,hK,hg⟩ := trinion_patch V₀ C s M
  refine ⟨K,hK,?_⟩
  intro R _ D z hz ho
  obtain ⟨a,b,u,hab,hu,hu₁,hu₂,hu₀,hw⟩ := hg R D hz ho
  refine ⟨a,b,hab,?_⟩
  intro E ha hb
  obtain ⟨t,ht,ht₀,ht',he⟩ := trinion_reading C R E ha hb D.disk hz ho u hu hu₁ hu₂ hu₀
  exact (hw t ht ht₀ ht').trans_eq (congrArg (K * ·) he)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
