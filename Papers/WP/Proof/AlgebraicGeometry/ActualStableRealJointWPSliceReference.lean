import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceSmoothPatch

/-! The Deligne potential in complex coordinates and its actual fibre square. -/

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


open Relative

theorem reference_square (hx : x ∈ smoothOpen hr i) :
    letI := hx.2
    ∃ (S : Sys) (A : Relative.Curvature
        (S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁))) (p : Model d₀ → ℝ),
      S.Framed R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ A ∧
      ContDiffAt ℝ ∞ p (c₀ x) ∧
      (∀ᶠ y in 𝓝 x, deligneValue μ hW i y = 2 * π ^ 2 * p (c₀ y)) ∧
      ∀ u v : Model d₀,
        let C := S.familyCover R₀ hx.1 D₀ (atlas hr) (atlas hr₁)
        (∀ k, Integrable (C.square A u v k)) ∧
          hessian (Hermitian.J d₀) p u v (c₀ x) = ∑ k, ∫ z, C.square A u v k z := by
  let _ := hx.2
  obtain ⟨S, A, g₁, f, ha, hs, he⟩ :=
    norm_germ R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ hW (forget hr)
  let B := W.patch i (c₀ x) hx.1
  let F := Display.full g₁ A f
  let p := fun y => F.potential y - Real.log (Complex.normSq (B.coeff y))
  have hd := W.contains i (c₀ x) hx.1
  have hc := B.analytic _ hd
  have hn := B.window.nonzero hd
  have hq : ContDiffAt ℝ ∞ (fun y => Complex.normSq (B.coeff y)) (c₀ x) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact (hc.restrictScalars (𝕜 := ℝ)).contDiffAt.norm_sq ℂ
  have hp : ContDiffAt ℝ ∞ p (c₀ x) :=
    F.smooth.contDiffAt.sub (hq.log (Complex.normSq_pos.mpr hn).ne')
  refine ⟨S, A, p, ha, hp, ?_, ?_⟩
  · filter_upwards [(smooth_open hr i).eventually_mem hx,
      (c₀).continuous.continuousAt.eventually he,
      (c₀).continuous.continuousAt.eventually (B.isOpen.eventually_mem hd)] with y hy he' hy'
    let _ := hy.2
    have hne : Complex.normSq (B.coeff (c₀ y)) ≠ 0 :=
      (Complex.normSq_pos.mpr (B.window.nonzero hy')).ne'
    rw [deligneValue_eq μ hW i hy, he' hy.1 hy.2,
      Real.log_div (Real.exp_pos _).ne' hne, Real.log_exp]
  intro u v
  let h := F.symbol g₁ A f hs rfl
  refine ⟨h.integrable u v, ?_⟩
  have hE : ∀ᶠ y in 𝓝 (c₀ x), F.potential y = p y + Real.log (Complex.normSq (B.coeff y)) :=
    Eventually.of_forall fun _ => (sub_add_cancel _ _).symm
  exact (Relative.gauge hp hc hn hE u v).symm.trans (h.hessian_eq u v)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
