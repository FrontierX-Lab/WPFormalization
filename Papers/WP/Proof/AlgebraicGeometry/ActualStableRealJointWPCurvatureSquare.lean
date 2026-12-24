import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvaturePoint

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
namespace Drop.Several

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
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_count qₙ)) ((domains (stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "Fr" p:max => Surface.fibreFrame
  (LocalChart.point (FramedChart.coordinates ((Q₅) (Patch.i (D)))) ((L) p))
  (FramedChart.frames ((Q₅) (Patch.i (D))) 0)

theorem sphere_square (hy : y ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i y).prestable.projection]
    (h : S.RegularSlice R₄ hx D₄ (atlas h₄) (atlas h₅) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ p in 𝓝 (y, z), offSection hx S k p)
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u z)
    (hu' : ∀ᶠ w in 𝓝 z, ∃ _ : Smooth (G(y, w)).prestable.projection,
      Surface.marked h₅ (3 : Fin (qₙ + 4)) = loc h₅ (G(y, w)) false (u w))
    {s : ℂ} (hs : ∃ _ : Smooth (G(y, z)).prestable.projection,
      normalizedScale (G(y, z)) (Fr(y, z)) = s) :
    (markedSphereMetric h₄).normSq (D).i ((L) (y, z)) =
      Complex.normSq (deriv u z / (s * (u z - 1))) /
        (2 * Real.exp (leafLog (markedSphereMetric h₄) hx S k (y, z))) := by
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
  have hδ₁ : AnalyticAt ℂ δ.symm (δ z) :=
    (((T.regular_centre R₄ hy D₄ (atlas h₄) (atlas h₅)).disk r).holomorphic
      (h.disk k) (δ.map_source hδ)).1
  have ht := ball_subset_ball (T.disk r).small_lt.le (h.transfer hy T k r hδ).1
  have he := (leaf_read_frame (markedSphereMetric h₄) U₄ hx S k (fun _ _ _ => rfl) (T.patch r)
    δ ha hn
    ht hδ' hl hv (leaf_arrow h hy T k r hδ hp)).1
  obtain ⟨hG, hs⟩ := hs
  obtain ⟨f, hf⟩ := sphere_retained (T.disk r) hp.self_of_nhds ht (h.transfer hy T k r hδ).2 hδ'
  change hyperbolicSquare h₄ U₄ (D).i ((L) (y, z)) = _
  rw [square_read, ← hs, he]
  obtain ⟨_, hu₀⟩ := hu'.self_of_nhds
  refine Surface.Sphere.Universal.moving_weight U₄ f (T.disk r) _ δ hδ ha hδ₁ hn ht hδ'
    hf hu hu₀ ?_
  have hi : Tendsto (fun w : ℂ => (y,w)) (𝓝 z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hi.eventually hp, hi.eventually ho, hu', h.transfer_near hy T k r hδ,
    ha.continuousAt.eventually (isOpen_ball.eventually_mem ht)] with w hw ho' hw' he' ht'
  exact sphere_point hx S k (T.disk r) hw ho' ht' he' hw'

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
