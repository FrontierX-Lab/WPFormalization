import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLogGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickFactorArea

/-! A cylinder bound for the density on a punctured rational curve. -/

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


local notation "F" => flatRead C R E D
local notation "p" i:max => read h₃ C false (E (Surface.marked h i))

open Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.BorderedWP
local notation "RR" => markedImage (Classical.choose (V₀ R))
local notation "P₀" => develop h V₀ R

include hz ho ha hb in
theorem cylinder_bound {r : ℝ} (hr : 0 < r)
    (hs : ∀ i, i ≠ a → i ≠ b → r ≤ |Real.log ‖p i‖ - Real.log ‖F z‖|) :
    Real.exp (hyperbolicLog h V₀ D z) ≤ 8 / r ^ 2 *
      (Complex.normSq (deriv (F) z) / Complex.normSq (F z)) := by
  obtain ⟨hn,hd,hc⟩ := flat_ordinary C R E ha hb D hz ho
  obtain ⟨t,ht,ht₀,he,he'⟩ := log_germ hd hn
  let A := fun w => E.symm (loc h₃ C false (F z * Complex.exp w))
  have hA : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ A := by
    have hf : ContDiff ℂ ∞ (fun w => F z * Complex.exp w) :=
      contDiff_const.mul (Complex.contDiff_exp)
    exact (E.symm.contMDiff.of_le (by simp)).comp
      ((loc_analytic h₃ C false).comp hf.contMDiff)
  rw [← he']
  apply factor_area (linearGroup (RR)) hr (P₀ ∘ A) _ _ (uniformized_disk h (P₀) D hz) _
    ht ht₀
  · exact fun w _ => (((P₀).contMDiff.of_le (by simp)).comp hA) w
  · intro w hw
    apply (ordinary_iff (V₀ R).choose).mpr
    intro i hi
    rw [← develop_mark h V₀ i] at hi
    exact exp_ordinary C R E ha hb hn hs w hw i ((P₀).injective hi)
  · filter_upwards [he,hc] with y hy hy'
    change (P₀) (parametrization h D y) = (P₀) (E.symm (loc h₃ C false
      (F z * Complex.exp (t y))))
    rw [← hy,← hy', Diffeomorph.symm_apply_apply]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
