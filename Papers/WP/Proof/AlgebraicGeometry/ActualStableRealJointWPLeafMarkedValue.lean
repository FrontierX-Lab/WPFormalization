import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourSquare


/-! The real four-point leaf density in the relative affine coordinate. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog fourMetric hx S k
local notation "w₄" => leafWeight fourMetric hx S k


open Physical.Holonomy.Goldman.Periods.Filling

theorem fourth_affine_value (hy : y ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i y).prestable.projection]
    (h : S.RegularSlice R₄ hx D₄ (atlas h₄) (atlas h₅) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ p in 𝓝 (y, z), offSection hx S k p)
    {u : ℂ → ℂ} (hu : ∀ᶠ w in 𝓝 z, ∃ _ : Smooth (G(y, w)).prestable.projection,
      Surface.marked h₅ (3 : Fin 5) = loc h₅ (G(y, w)) false (u w)) :
    ReadsArea (develop h₄ U₄ (Y') ∘ loc h₄ (Y') false ∘ (fun w => (u w)⁻¹)) z
      (φ₄ (y, z)) := by
  obtain ⟨T⟩ := disk_system h₄ ((domains h₄).curve i y)
  obtain ⟨r, hδ, hδ'⟩ := leaf_centre h hy T k hz ho.self_of_nhds
  let δ := h.sliceChange hy T k r
  have hv := observed_valid hp.self_of_nhds ho.self_of_nhds
  have ha : AnalyticAt ℂ δ z := h.analytic hy T k r hδ
  have hn : deriv δ z ≠ 0 := by
    have hh : (fderiv ℝ δ z).det ≠ 0 := h.jacobian hy T k r hδ
    have hm : |(fderiv ℝ δ z).det| = Complex.normSq (deriv δ z) := by
      rw [ha.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
      rfl
    exact Complex.normSq_pos.mp (hm ▸ abs_pos.mpr hh)
  have ht := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r hδ).1
  have he := (leaf_read_frame fourMetric U₄ hx S k (fun _ _ _ => rfl) (T.patch r) δ ha hn
    ht hδ' hl hv (leaf_arrow h hy T k r hδ hp)).1
  rw [he]
  refine read_param U₄ (T.disk r) ht hδ' ha hn ?_
  have hi : Tendsto (fun w : ℂ => (y, w)) (𝓝 z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hi.eventually hp, hi.eventually ho, hu, h.transfer_near hy T k r hδ,
    ha.continuousAt.eventually (isOpen_ball.eventually_mem ht)] with w hw ho' hw' he' ht'
  have hm := fourth_point hx S k (T.disk r) hw ho' ht' he' hw'
  rw [← param_point h₄ (T.disk r) ht'] at hm
  refine (moves_position hm ?_).2.symm
  intro j hj
  apply ho' j
  rw [he', ← param_point h₄ (T.disk r) ht', hj]
  exact pullback.lift_fst _ _ _


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
