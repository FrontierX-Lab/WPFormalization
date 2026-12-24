import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafWeightTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusResidual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen

/-! The isolated marks contribute no defects to the partition identity. -/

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

section
local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight N₄ hx S l
local notation "φ₁" => leafLog N₄ hx S l


omit [Smooth ((domains hr).curve i x).prestable.projection]
  in
theorem fibre_weight_cancel (F : Fin S.size → ℂ → ℝ)
    (hi : ∀ j, IntegrableOn (F j) (tsupport (S.weight j j)))
    (he : ∀ a b, ∀ w ∈ ((S.disk a).small.change (S.disk b).small).source,
      (∀ t, (S.disk a).point w ≠ (Y).prestable.marks t) →
        F a w = F b (((S.disk a).small.change (S.disk b).small) w)) :
    (∑ a, ∫ w, F a w * Plane.dd (S.weight a a) w) = 0 := by
  refine weight_cancel S.cover F hi ?_
  intro a b
  have hn : ∀ᵐ w : ℂ, w ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with w hw hz
  apply he a b w hz
  intro t h
  exact hw ((S.patch a).isolated w
    (ball_subset_closedBall (ball_subset_ball (S.disk a).small_lt.le hz.1)) t h)

theorem fibre_residual_cancel (u v : Model d₄)
    (hi : ∀ j, IntegrableOn (Relative.restrict x
      (residual J₄ (leafLog N₄ hx S j) u v)) (tsupport (S.weight j j))) :
    (∑ j, ∫ w, residual J₄ (leafLog N₄ hx S j) u v (x, w) *
      Plane.dd (S.weight j j) w) = 0 := by
  exact fibre_weight_cancel S _ hi fun a b _ hz ho => fibre_residual hx S a b hz ho u v

end

/- Finite mass of the actual geodesic curvature on every chart. -/
section
open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k


theorem fibre_weighted_residual (b c : Model d₄) :
    Integrable (fun z => (wt₅) z * (Real.exp (φ₄ (x,z)) * (F₄ b c) z)) := by
  refine mass_weighted ⟨S.weight_smooth k k, S.weight_compact k⟩ ?_
    (fibre_local_mass hx S k b c).2
  intro z hz hn
  obtain ⟨hf, hg⟩ := (fibre_off_residual hx S k b c z hz hn).self_of_nhds
  exact hg.continuousAt.rexp.mul hf.continuousAt

theorem fibre_weight_support (b c : Model d₄) :
    IntegrableOn (F₄ b c) (tsupport (wt₅)) := by
  exact (test_integrable ⟨S.weight_smooth k k, S.weight_compact k⟩
    (fun z hz hn => (fibre_off_residual hx S k b c z hz hn).mono fun _ h => h.1)
    (fibre_local_mass hx S k b c).1).1

theorem fibre_vanishing_weight (b c : Model d₄) :
    (∑ j, ∫ w, residual J₄ (leafLog N₄ hx S j) b c (x, w) *
      Plane.dd (S.weight j j) w) = 0 :=
  fibre_residual_cancel hx S b c fun j => fibre_weight_support hx S j b c

end

/- The exact residual Laplacian on a punctured marked stable fibre. -/
section
local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k



open Puncture
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k

theorem fibre_mass_formula (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    4 * π * Plane.dd (R₅ u v) z =
      -4 * Real.exp (φ₄ (x, z)) * (R₅ u v) z - (tr₅ u v z) := by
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
  have hw (a b : B) : hessian K w₄ a b (x, z) = -hessian K f a b (x, z) := by
    rw [fibre_hessian hx S k hz ho, total_germ hg]
  have hr : residual J₄ f u v (x, z) = residual J₄ φ₄ u v (x, z) :=
    congrArg Complex.im (geo_germ hc Z₄ (basePair J₄ u) (basePair J₄ v)).self_of_nhds
  have ht : 2 * π ^ 2 * twoTwo (hessian K w₄) (hessian K w₄) (hor u) (hor v) A₄ B₄ (x, z) =
      -4 * Real.exp (f (x, z)) * residual J₄ f u v (x, z) := by
    simp only [twoTwo, hw, neg_mul_neg]
    exact coefficient_square J₄ hf u v _ hq
  rw [hr, hg.self_of_nhds, fibre_differential hx S k hz ho] at ht
  change 4 * π * hessian Radial.J (R₅ u v) 1 Complex.I z =
    -4 * Real.exp (φ₄ (x, z)) * residual J₄ φ₄ u v (x, z) - _
  linear_combination ht

end

/- Weighted trace and Laplacian masses on the full disk. -/
section
local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k



open Puncture
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k

theorem fibre_weighted_mass (u v : Model d₄) (hn : z ≠ 0) :
    4 * π * ((wt₅) z * Plane.dd (R₅ u v) z) =
      -4 * ((wt₅) z * (Real.exp (φ₄ (x, z)) * (R₅ u v) z)) - (wt₅) z * (tr₅ u v z) := by
  by_cases h : (wt₅) z = 0
  · simp [h]
  have hz := S.weight_inner k (subset_tsupport _ h)
  have ho := fun t (ht : (S.disk k).point z = (Y).prestable.marks t) => hn ((S.patch k).isolated z
    (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)) t ht)
  linear_combination (wt₅) z * fibre_mass_formula hx S k hz ho u v

theorem fibre_trace_mass (u v : Model d₄)
    (ht : Integrable (fun z => (wt₅) z * (Real.exp (φ₄ (x, z)) * (R₅ u v) z)))
    (hd : Integrable (fun z => (wt₅) z * Plane.dd (R₅ u v) z)) :
    Integrable (fun z => (wt₅) z * (tr₅ u v z)) := by
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by
    rw [ae_iff]
    simp
  apply ((ht.const_mul (-4)).sub (hd.const_mul (4 * π))).congr
  filter_upwards [hn] with z hz
  dsimp only [Pi.sub_apply]
  linear_combination -(fibre_weighted_mass hx S k u v hz)

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
