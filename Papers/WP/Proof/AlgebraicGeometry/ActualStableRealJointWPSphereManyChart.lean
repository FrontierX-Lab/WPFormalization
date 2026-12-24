import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyPosition

/-! Affine coordinates of the universal marked point. -/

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

local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
open Physical.Holonomy.Goldman.Periods.Filling

local notation "G₀" p:max => Pieces.curve (domains h₄) i (Prod.fst p)
theorem sphere_affine_value (hy : y ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i y).prestable.projection]
    (h : S.RegularSlice R₄ hx D₄ (atlas h₄) (atlas h₅) y)
    (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hl : AnalyticAt ℂ (L) (y, z))
    (hp : ∀ᶠ p in 𝓝 (y, z),
      Patch.observes (j := i) (forget h₄) (D).i ((L) p) p.1 ((H) p))
    (ho : ∀ᶠ p in 𝓝 (y, z), offSection hx S k p)
    {u : ℂ → ℂ} (hu : ∀ᶠ w in 𝓝 z, ∃ _ : Smooth (G(y, w)).prestable.projection,
      Surface.marked h₅ (3 : Fin (qₙ + 4)) = loc h₅ (G(y, w)) false (u w)) :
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
  have he := (leaf_read_frame (markedSphereMetric h₄) U₄ hx S k (fun _ _ _ => rfl) (T.patch r)
    δ ha hn
    ht hδ' hl hv (leaf_arrow h hy T k r hδ hp)).1
  rw [he]
  refine Universal.read_param U₄ (T.disk r) ht hδ' ha hn ?_
  have hi : Tendsto (fun w : ℂ => (y, w)) (𝓝 z) (𝓝 (y, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hi.eventually hp, hi.eventually ho, hu, h.transfer_near hy T k r hδ,
    ha.continuousAt.eventually (isOpen_ball.eventually_mem ht)] with w hw ho' hw' he' ht'
  have hm := sphere_point hx S k (T.disk r) hw ho' ht' he' hw'
  rw [← param_point h₄ (T.disk r) ht'] at hm
  refine (Universal.moves_position hm ?_).2.symm
  intro j hj
  apply ho' j
  rw [he', ← param_point h₄ (T.disk r) ht', hj]
  exact pullback.lift_fst _ _ _



set_option maxHeartbeats 600000 in
-- Chart contractions involve two successive base changes of the same family.
theorem sphere_affine_chart (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ j, (S.disk k).point z ≠ (Y).prestable.marks j) :
    ∃ a : B → ℂ, AnalyticAt ℂ a (x, z) ∧
      (∀ᶠ w in 𝓝 z, parametrization h₄ (S.disk k) w = loc h₄ (Y) false (a (x, w))) ∧
      ∀ᶠ p in 𝓝 (x, z), ∃ _ : Smooth (G₀ p).prestable.projection,
        ReadsArea (develop h₄ U₄ (G₀ p) ∘ loc h₄ (G₀ p) false ∘ fibreMap a p) p.2 (φ₄ p) := by
  have hr' := S.regular_slices R₄ hx D₄ (atlas h₄) (atlas h₅)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ht := (D).observes_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd
  have hl := ((D).sheet_near R₄ hx D₄ (atlas h₄) (atlas h₅) hd).1
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hv := observed_valid ht.self_of_nhds he.self_of_nhds
  obtain ⟨u, hu, hu'⟩ := marked_affine h₅ (D).i hv (3 : Fin (qₙ + 4)) (by
    intro h
    exact absurd (show (3 : ℕ) = 2 from congrArg Fin.val h) (by decide))
  let a := fun p : B => (u ((L) p))⁻¹
  have hu₀ := hl.continuousAt.eventually hu'
  have hi : Tendsto (fun w => (x, w)) (𝓝 z) (𝓝 (x, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hp : ∀ᶠ w in 𝓝 z, u ((L) (x, w)) ≠ 0 ∧
      parametrization h₄ (S.disk k) w = loc h₄ (Y) false (a (x, w)) := by
    filter_upwards [hi.eventually ht, hi.eventually he, hi.eventually hu₀,
      isOpen_ball.eventually_mem hz] with w hw he' hu₁ hw'
    have hw₁ := ball_subset_ball (S.disk k).small_lt.le hw'
    have hF := (D).family_at R₄ hx D₄ (atlas h₄) (atlas h₅) (ball_subset_closedBall hw₁)
    have hm := sphere_point hx S k (S.disk k) hw he' hw₁ hF hu₁
    rw [← param_point h₄ (S.disk k) hw₁] at hm
    refine Universal.moves_position hm ?_
    intro j hj
    apply he' j
    rw [hF, ← param_point h₄ (S.disk k) hw₁, hj]
    exact pullback.lift_fst _ _ _
  refine ⟨a, (hu.comp hl).inv hp.self_of_nhds.1, hp.mono fun _ h => h.2, ?_⟩
  have hy := continuous_fst.tendsto (x, z)
  filter_upwards [hy.eventually hr', hy.eventually (Patch.smooth_near hx inferInstance),
    (continuous_snd.tendsto (x, z)).eventually (isOpen_ball.eventually_mem hz),
    ht.eventually_nhds, he.eventually_nhds, hl.eventually_analyticAt, hu₀.eventually_nhds]
    with q hq hy' hs ht' he' hl' hu₁
  let _ := hy'.2
  have hq' : Tendsto (fun w => (q.1, w)) (𝓝 q.2) (𝓝 q) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨hy'.2, sphere_affine_value hx S k hy'.1 hq hs hl' ht' he' (u := fun w =>
    u ((L) (q.1, w))) (hq'.eventually hu₁)⟩


end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
