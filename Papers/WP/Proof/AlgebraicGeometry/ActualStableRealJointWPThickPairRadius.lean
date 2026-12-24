import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickTrinionArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickRoots

/-! Compare arbitrary pair coordinates on a disk separated from all old marks. -/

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

theorem pair_radius (E J : Surface h R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface h₃ C)
    (hm : ∀ i, ∃ j, J (Surface.marked h j) = Surface.marked h₃ i)
    {a b : Fin n} (ha : E (Surface.marked h a) = loc h₃ C false 0)
    (hb : E (Surface.marked h b) = loc h₃ C true 0)
    (D : Disk R.prestable.projection) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (ho : ∀ j, D.point z ≠ R.prestable.marks j)
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ t ∈ ball (flatRead C R J D z) r,
      ∀ j, (L₀) t ≠ J (Surface.marked h j)) :
    Complex.normSq (deriv (flatRead C R E D) z) / Complex.normSq (flatRead C R E D z) ≤
      (2 / r) ^ 2 * Complex.normSq (deriv (flatRead C R J D) z) := by
  obtain ⟨i,hi⟩ := hm (three h₃ 0)
  obtain ⟨j,hj⟩ := hm (three h₃ 2)
  rw [← loc_zero] at hi
  rw [← loc_infty] at hj
  obtain ⟨_,hd,hf⟩ := flat_ordinary C R J hi hj D hz ho
  let f := flatRead C R J D
  let e := J.symm.trans E
  have he (y : Surface h R) : e (J y) = E y := by
    change E (J.symm (J y)) = _
    rw [Diffeomorph.symm_apply_apply]
  have h₀ : ∀ t ∈ ball (f z) r, e ((L₀) t) ≠ (L₀) 0 ∧ e ((L₀) t) ≠ loc h₃ C true 0 := by
    intro t ht
    rw [← ha,← hb,← he,← he]
    exact ⟨e.injective.ne (hs t ht a),e.injective.ne (hs t ht b)⟩
  let g := expression e false false
  have hg : DifferentiableAt ℂ g (f z) := expression_diff e (j := false)
    (h₀ (f z) (mem_ball_self hr)).2
  have h₁ : flatRead C R E D =ᶠ[𝓝 z] g ∘ f := by
    filter_upwards [hf] with t ht
    change read h₃ C false (E _) = read h₃ C false (e ((L₀) (flatRead C R J D t)))
    rw [← ht,he]
  have h₂ : Complex.normSq (deriv g (f z) / g (f z)) ≤ (2 / r) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (trinion_radius e hr h₀) _
  rw [map_div₀] at h₂
  have hd' : DifferentiableAt ℂ f z := hd
  rw [h₁.deriv_eq,deriv_comp z hg hd', h₁.self_of_nhds,Function.comp_apply,Complex.normSq_mul,
    ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right h₂ (Complex.normSq_nonneg _)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
