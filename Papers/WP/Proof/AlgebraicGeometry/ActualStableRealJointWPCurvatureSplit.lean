import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceLeviSplit

/-! One framed system computes the entire alternating form at each smooth point. -/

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


open Surface Relative Origin

theorem chart_skew {d : ℕ} {p : RealModel d} {f : RealModel d → ℝ} {q : Model d → ℝ}
    (a : ℝ) (hq : ContDiffAt ℝ ∞ q (complexify d p))
    (he : ∀ᶠ y in 𝓝 p, f y = a * q (complexify d y)) (u v : RealModel d) :
    hessian (SmoothCurves.rotation d) f u v p =
      a * hessian (Hermitian.J d) q (complexify d u) (complexify d v) (complexify d p) := by
  have hc (w : RealModel d) :
      Hermitian.J d (complexify d w) = complexify d (SmoothCurves.rotation d w) :=
    (complex_rotation w).symm
  rw [hessian,hessian,hc,hc,chart_second a hq he,chart_second a hq he]
  ring

theorem simultaneous_split (hx : x ∈ smoothOpen hr i) (U : UniformizesCurves hr)
    (hN : ∀ b z, z ∈ valid hr₁ b → N.normSq b z = hyperbolicSquare hr U b z)
    (hu : ∀ (T : Sys) (k : Fin T.size),
      Slice.SmoothIntegral (c₀ x) (weightedKernel μ N hx T k)) :
    letI := hx.2
    ∃ (S : Sys) (A : Relative.Curvature
        (S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁))),
      S.Framed R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ A ∧
      let C := S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
      ∀ u v : V, (∀ k, Integrable (C.square A (c₀ u) (c₀ v) k)) ∧
        hessian (SmoothCurves.rotation d₀) (interiorValue μ N hW i) u v x =
          2 * π ^ 2 * ((∑ k, ∫ z, C.square A (c₀ u) (c₀ v) k z) +
            ∑ k, hessian (Hermitian.J d₀) (push (weightedKernel μ N hx S k))
              (c₀ u) (c₀ v) (c₀ x)) := by
  let _ := hx.2
  obtain ⟨S, A, p, ha, hp, he, hs⟩ := reference_square μ hW hx
  let g := fun k => push (weightedKernel μ N hx S k)
  have hd (k : Fin S.size) : ContDiffAt ℝ ∞ (g k) (c₀ x) := (hu S k).2
  have hg : ContDiffAt ℝ ∞ (∑ k, g k) (c₀ x) := by
    rw [show (∑ k, g k) = fun y => ∑ k, g k y by ext; simp]
    exact ContDiffAt.sum fun k _ => hd k
  have h : ∀ᶠ y in 𝓝 x, interiorValue μ N hW i y =
      2 * π ^ 2 * (p + ∑ k, g k) (c₀ y) := by
    filter_upwards [interior_from_fixed μ N hW hx S U hN (fun k => (hu S k).1), he]
      with y hy hy'
    rw [hy, hy', Pi.add_apply, Finset.sum_apply, mul_add]
    rfl
  refine ⟨S, A, ha, fun u v => ⟨ (hs (c₀ u) (c₀ v)).1, ?_⟩⟩
  rw [chart_skew (q := p + ∑ k, g k) _ (hp.add hg) h, Slice.hessian_add _ hp hg,
    Slice.hessian_sum_at _ g hd, (hs (c₀ u) (c₀ v)).2]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
