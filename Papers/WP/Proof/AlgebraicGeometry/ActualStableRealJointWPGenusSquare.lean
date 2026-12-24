import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusArcs
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusArcWeight

/-! An exact local formula for the actual hyperbolic source metric. -/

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
namespace Drop.Genus

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "Fr" p:max => Surface.fibreFrame
  (LocalChart.point (FramedChart.coordinates ((Q₅) (Patch.i (D)))) ((L) p))
  (FramedChart.frames ((Q₅) (Patch.i (D))) 0)

set_option maxHeartbeats 530000 in
-- Compare the vertical Jacobian of the arc to the metric in the lower chart.
theorem marked_square (hy : y ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i y).prestable.projection]
    (h : S.RegularSlice R₄ hx D₄ (atlas h₄) (atlas h₅) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ p in 𝓝 (y, z), offSection hx S k p)
    {c : ℂ} {f : ℂ → ℂ} (h₀ : ArcOn hx S k (y, z) c f) :
    c * deriv f 0 ≠ 0 ∧ (markedMetric h₄).normSq (D).i ((L) (y, z)) =
      Complex.normSq ((c * deriv f 0)⁻¹) /
        (2 * Real.exp (leafLog (markedMetric h₄) hx S k (y, z))) := by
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
  have he := (leaf_read_frame (markedMetric h₄) U₄ hx S k (fun _ _ _ => rfl) (T.patch r)
    δ ha hn
    ht hδ' hl hv (leaf_arrow h hy T k r hδ hp)).1
  obtain ⟨hG,m,b,l,t,ht₀,hat,hd,hf₀,haf,hb⟩ := h₀
  have hf := haf.continuousAt.tendsto
  rw [hf₀] at hf
  have ht' := hat.continuousAt.tendsto
  rw [ht₀] at ht'
  have hu : ∀ᶠ w in 𝓝 (0 : ℂ), b.D.point (t w) ≫ m.iso.hom =
      (T.disk r).point ((δ ∘ f) w) := by
    filter_upwards [hb,hf.eventually (h.transfer_near hy T k r hδ),
      hf.eventually (ha.continuousAt.eventually (isOpen_ball.eventually_mem ht)),
      ht'.eventually (closedBall_mem_nhds _ b.D.pos)] with w hw hw' hδw htw
    apply pullback.hom_ext
    · rw [Category.assoc]
      exact hw.trans hw'
    change (_ ≫ m.iso.hom) ≫ (Y').prestable.projection = _
    rw [Category.assoc,m.hom_over]
    exact (b.D.ground_eq htw).trans ((T.disk r).ground_eq (ball_subset_closedBall hδw)).symm
  have ha₀ : AnalyticAt ℂ δ (f 0) := by rwa [hf₀]
  have h₁ := arc_weight hr (C := (Y')) U₄ m b l (Fr(y, z)) (T.disk r)
    ht₀ hat hd (ha₀.comp haf) (by rw [Function.comp_apply,hf₀];exact ht)
    (by rw [Function.comp_apply,hf₀];exact hδ') hu
  rw [deriv_comp _ ha₀.differentiableAt haf.differentiableAt,Function.comp_apply,hf₀,
    mul_left_comm] at h₁
  have hh := right_ne_zero_of_mul h₁.1
  refine ⟨hh,?_⟩
  change hyperbolicSquare h₄ U₄ (D).i ((L) (y, z)) = _
  rw [square_read,h₁.2,he,Real.exp_add,Real.exp_log (Complex.normSq_pos.mpr hn),
    map_inv₀,Complex.normSq_mul,map_inv₀]
  field_simp

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
