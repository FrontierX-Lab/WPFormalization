import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiGerm

/-! All components of the curvature in an actual marked family of stable curves. -/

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
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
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
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)

section
theorem fibre_hessian_near (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) :
    ∀ᶠ p in 𝓝 (x, z), (∀ᶠ q in 𝓝 p, offSection hx S k q) → ∀ u v : B,
      hessian K (leafWeight N₄ hx S k) u v p =
      -hessian K (leafLog N₄ hx S k) u v p := by
  have h₁ := leaf_regular N₄ U₄ hx S k (fun _ _ _ => rfl) hz
  have h₂ := leaf_regular_near N₄ U₄ hx S k (fun _ _ _ => rfl) hz
  filter_upwards [h₁.eventually_nhds, h₂.eventually_nhds, marked_ratio hx S k hz]
    with p hw hl hr' ho
  obtain ⟨c, hc, hn, he⟩ := hr' ho
  exact total_logarithmic ((ho.eventually_nhds.mp hl).mono fun _ h => h.1)
    ((ho.mp hw).mono fun _ h => h.1) hc hn he

theorem fibre_hessian (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : B) :
    hessian K (leafWeight N₄ hx S k) u v (x, z) =
      -hessian K (leafLog N₄ hx S k) u v (x, z) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  exact (fibre_hessian_near hx S k hz).self_of_nhds he u v

end

/- The curvature square and trace identity on every unmarked fibre germ. -/
section
local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


theorem leaf_hessian_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f g : E → ℝ} (he : f =ᶠ[𝓝 p] g) (J : E → E) (u v : E) :
    hessian J f u v p = hessian J g u v p := by
  have hd (w : E) : dir w f =ᶠ[𝓝 p] dir w g :=
    he.eventuallyEq_nhds.mono fun _ h =>
      congrArg (fun F : E →L[ℝ] ℝ => F w) (h.fderiv_eq (𝕜 := ℝ))
  simp only [hessian, dir, (hd (J v)).fderiv_eq (𝕜 := ℝ),
    (hd (J u)).fderiv_eq (𝕜 := ℝ)]

theorem fibre_differential (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    2 * π ^ 2 * twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
      traceWedge (deformation J₄ φ₄ u (x, z)) (deformation J₄ φ₄ v (x, z)) +
      4 * π * hessian Radial.J (Relative.restrict x (residual J₄ φ₄ u v)) 1 Complex.I z := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz)
  obtain ⟨f, hf, hg⟩ := extend_germ (hs.mono fun _ h => h.1)
  have hc : asComplex f =ᶠ[𝓝 (x, z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
  have hq : Equation Z₄ (asComplex f) (x, z) := by
    refine ⟨Eventually.of_forall fun _ => asComplex_smooth hf.contDiffAt,
      Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [hs.self_of_nhds.2.2.2, mixed_germ hc Z₄ Z₄, hc] with p hp ht hp'
    rw [ht, hp, Liouville.area, Liouville.area, hp']
  have hr : Relative.restrict x (residual J₄ f u v) =ᶠ[𝓝 z]
      Relative.restrict x (residual J₄ φ₄ u v) := by
    have ht : Tendsto (fun t => (x, t)) (𝓝 z) (𝓝 (x, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually (geo_germ hc Z₄ (basePair J₄ u) (basePair J₄ v))).mono
      fun _ h => congrArg Complex.im h
  have hw (a b : B) : hessian K w₄ a b (x, z) = -hessian K f a b (x, z) := by
    rw [fibre_hessian hx S k hz ho, leaf_hessian_germ hg]
  have hb (a) : deformation J₄ φ₄ a (x, z) = deformation J₄ f a (x, z) :=
    (beltrami_germ hg Z₄ (basePair J₄ a)).self_of_nhds.symm
  rw [hb, hb, ← leaf_hessian_germ hr]
  simp only [twoTwo, hw, neg_mul_neg]
  exact differential_identity J₄ hf u v x z hq

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
