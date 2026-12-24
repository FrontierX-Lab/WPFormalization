import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFlat

/-! Affine change of the trinion reading in one fixed pair chart. -/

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


variable (E : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C)
    {a b : Fin n} (ha : E (Surface.marked h a) = loc h₃ C false 0)
    (hb : E (Surface.marked h b) = loc h₃ C true 0)
    (D : Disk R.prestable.projection)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ j, D.point z ≠ R.prestable.marks j)


variable (u : R.prestable.curve ≅ C.prestable.curve)
    (hu : u.hom ≫ C.prestable.projection = R.prestable.projection)
    (hu₁ : R.prestable.marks a ≫ u.hom = C.prestable.marks 1)
    (hu₂ : R.prestable.marks b ≫ u.hom = C.prestable.marks 2)
    (hu₀ : D.point z ≫ u.hom = C.prestable.marks 0)

local notation "F" => flatRead C R E D


include hz ho ha hb hu hu₁ hu₂ hu₀ in
theorem trinion_reading :
    ∃ t : ℂ → ℂ, DifferentiableAt ℂ t z ∧ t z = 0 ∧
      (∀ᶠ y in 𝓝 z, D.point y ≫ u.hom = (loc h₃ C false (t y)).point) ∧
      Complex.normSq (deriv t z) = Complex.normSq (deriv (F) z) / Complex.normSq (F z) := by
  obtain ⟨hn,hd,hr'⟩ := flat_ordinary C R E ha hb D hz ho
  obtain ⟨J,hJ⟩ := analytic_trinion h R C u hu
  let e := E.symm.trans J
  have he (t : Surface h R) : e (E t) = J t := by
    change J (E.symm (E t)) = _
    rw [Diffeomorph.symm_apply_apply]
  have h₁ : e (loc h₃ C false 0) = loc h₃ C false 1 := by
    rw [← ha,he,loc_one]
    exact Surface.ext ((hJ _).trans hu₁)
  have h₂ : e (loc h₃ C true 0) = loc h₃ C true 0 := by
    rw [← hb,he,hb,loc_infty]
    exact Surface.ext ((hJ _).trans hu₂)
  have h₀ : e (loc h₃ C false (F z)) = loc h₃ C false 0 := by
    rw [← hr'.self_of_nhds,he,loc_zero]
    apply Surface.ext
    rw [hJ,param_point h D hz]
    exact hu₀
  let t := fun y => 1 - F y / F z
  have ht : HasDerivAt t (0 - deriv (F) z / F z) z :=
    (hasDerivAt_const z 1).sub (hd.hasDerivAt.div_const _)
  refine ⟨t,ht.differentiableAt,sub_eq_zero.mpr (div_self hn).symm,?_,?_⟩
  · filter_upwards [hr',isOpen_ball.eventually_mem hz] with y hy hy'
    have ht' := trinion_expression e h₂ hn h₁ h₀ (F y)
    rw [← hy,he] at ht'
    exact (congrArg (· ≫ u.hom) (param_point h D hy')).symm.trans
      ((hJ _).symm.trans (congrArg Surface.point ht'))
  rw [ht.deriv,zero_sub,Complex.normSq_neg,map_div₀]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
