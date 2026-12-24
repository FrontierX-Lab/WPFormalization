import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickLabels

/-! The trinion coefficient in a fixed coordinate with prescribed zero and pole. -/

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

def flatRead (w : ℂ) := read h₃ C false (E (parametrization h D w))


include hz ho ha hb in
theorem flat_ordinary :
    flatRead C R E D z ≠ 0 ∧ DifferentiableAt ℂ (flatRead C R E D) z ∧
      ∀ᶠ t in 𝓝 z, E (parametrization h D t) = loc h₃ C false (flatRead C R E D t) := by
  have hn (j : Fin n) : parametrization h D z ≠ Surface.marked (C := R) h j := by
    intro hh
    exact ho j ((param_point h D hz).symm.trans (congrArg Surface.point hh))
  have hn' : E (parametrization h D z) ≠ loc h₃ C true 0 :=
    (E.injective.ne (hn b)).trans_eq hb
  have ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (parametrization h D) z := by
    let _ := analytic_manifold h R
    exact (contMDiffAt_symm_of_mem_maximalAtlas
      (show diskChart h R D ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Surface h R) from
        IsManifold.subset_maximalAtlas (in_atlas h R D)) hz).of_le (by simp)
  have he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E ∘ parametrization h D) z :=
    ((E.contMDiff _).of_le (by simp)).comp z ht
  have hh : ∀ᶠ t in 𝓝 z, E (parametrization h D t) =
      loc h₃ C false (flatRead C R E D t) := by
    filter_upwards [he.continuousAt.eventually (eventually_ne_nhds hn')] with t ht'
    obtain ⟨u,hu⟩ := (loc_range h₃ C false _).mpr ht'
    change E (parametrization h D t) = _ at hu
    rw [flatRead,hu,read_loc]
  refine ⟨?_,?_,hh⟩
  · intro h₀
    exact hn a (E.injective (hh.self_of_nhds.trans (by rw [h₀]; exact ha.symm)))
  have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read h₃ C false)
      ((E ∘ parametrization h D) z) := by
    rw [Function.comp_apply,hh.self_of_nhds]
    exact read_analytic _ _ _ _
  exact (contMDiffAt_iff_contDiffAt.mp (hv.comp z he)).differentiableAt (by simp)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
