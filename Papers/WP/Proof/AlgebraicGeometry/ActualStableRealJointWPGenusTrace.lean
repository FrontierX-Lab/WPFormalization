import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusMass

/-! Diagonal integrability via a signed Green estimate on each punctured chart. -/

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



open Puncture
local notation "R₅" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k

theorem fibre_diagonal_mass (u : Model d₄)
    (hf : ∀ z ∈ tsupport (wt₅), z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (R₅ u(J₄ u)) y)
    (hi : ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (R₅ u(J₄ u)) z)
      (ball (0 : ℂ) r))
    (ht : Integrable (fun z => (wt₅) z * (Real.exp (φ₄ (x, z)) * (R₅ u(J₄ u)) z))) :
    Integrable (fun z => (wt₅) z * Plane.dd (R₅ u(J₄ u)) z) ∧
      Integrable (fun z => (wt₅) z * (tr₅ u(J₄ u) z)) := by
  suffices h : Integrable (fun z => (wt₅) z * Plane.dd (R₅ u(J₄ u)) z) from
    ⟨h, fibre_trace_mass hx S k u (J₄ u) ht h⟩
  refine upper_green ⟨S.weight_smooth k k, S.weight_compact k⟩ hf hi
    (ht.const_mul (-4 / (4 * π))) ?_
  intro z hn
  by_cases h : (wt₅) z = 0
  · simp [h]
  have hz := S.weight_inner k (subset_tsupport _ h)
  have ho := fun t (ht : (S.disk k).point z = (Y).prestable.marks t) =>
    hn ((S.patch k).isolated z
      (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)) t ht)
  have hw : 0 ≤ (wt₅) z := by
    rw [System.weight, System.total]
    exact mul_nonneg (S.disk k).pad.nonneg (div_nonneg
      ((S.disk k).cutoff_nonneg _) (Finset.sum_nonneg fun j _ => (S.disk j).cutoff_nonneg _))
  have hq : 0 ≤ (tr₅ u(J₄ u) z) := by
    rw [fibre_diagonal hx S k hz ho]
    exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < 4 * π by positivity)
  rw [fibre_weighted_mass hx S k u (J₄ u) hn]
  apply (sub_le_self _ (mul_nonneg hw hq)).trans
  apply le_of_eq
  field_simp

end

/- A pointwise bound for mixed trace components by the two diagonal components. -/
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

open scoped ComplexConjugate

theorem fibre_trace_bound (u v : Model d₄) (hn : z ≠ 0) :
    -((wt₅) z * (tr₅ u v z)) ≤
      (wt₅) z * (tr₅ u (J₄ u) z) + (wt₅) z * (tr₅ v (J₄ v) z) := by
  by_cases h : (wt₅) z = 0
  · simp [h]
  have hz := S.weight_inner k (subset_tsupport _ h)
  have ho := fun t (ht : (S.disk k).point z = (Y).prestable.marks t) =>
    hn ((S.patch k).isolated z
      (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)) t ht)
  have hw : 0 ≤ (wt₅) z := by
    rw [System.weight, System.total]
    exact mul_nonneg (S.disk k).pad.nonneg (div_nonneg
      ((S.disk k).cutoff_nonneg _) (Finset.sum_nonneg fun j _ => (S.disk j).cutoff_nonneg _))
  rw [← mul_add, ← mul_neg, fibre_diagonal hx S k hz ho, fibre_diagonal hx S k hz ho,
    deformation, deformation, beltrami, beltrami, trace_beta]
  let a := tangent J₄ φ₄ u (x, z)
  let b := tangent J₄ φ₄ v (x, z)
  have hi : (a * conj b).im ≤ Complex.normSq a + Complex.normSq b := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    nlinarith [sq_nonneg (a.re + b.im), sq_nonneg (a.im - b.re),
      sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [← mul_add, ← neg_mul, ← neg_mul, neg_neg]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

end

/- Integrability of the off-diagonal residual Laplacian and the mixed trace. -/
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

theorem fibre_hessian_mass (u v : Model d₄)
    (hf : ∀ b c, ∀ z ∈ tsupport (wt₅), z ≠ 0 → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (R₅ b c) y)
    (hi : ∀ b c, ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (R₅ b c) z)
      (ball (0 : ℂ) r))
    (ht : ∀ b c, Integrable (fun z => (wt₅) z * (Real.exp (φ₄ (x, z)) * (R₅ b c) z))) :
    Integrable (fun z => (wt₅) z * Plane.dd (R₅ u v) z) := by
  have hd (b : Model d₄) := (fibre_diagonal_mass hx S k b (hf _ _) (hi _ _) (ht _ _)).2
  have hg := (((ht u v).const_mul (-4)).add ((hd u).add (hd v))).const_mul ((4 * π)⁻¹)
  refine upper_green ⟨S.weight_smooth k k, S.weight_compact k⟩ (hf u v) (hi u v) hg ?_
  intro z hn
  rw [le_inv_mul_iff₀ (by positivity), fibre_weighted_mass hx S k u v hn]
  simp only [Pi.add_apply, sub_eq_add_neg]
  exact add_le_add_right (fibre_trace_bound hx S k u v hn) _

end

/- The total residual Laplacian vanishes on each marked stable fibre. -/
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


theorem fibre_residual_laplacian (u v : Model d₄) :
    Integrable (fun z => (wt₅) z * Plane.dd (F₄ u v) z) := by
  exact fibre_hessian_mass hx S k u v
    (fun b c z hz hn => (fibre_off_residual hx S k b c z hz hn).mono fun _ h => h.1)
    (fun b c => (fibre_local_mass hx S k b c).1) (fibre_weighted_residual hx S k)

theorem fibre_integrable_trace (u v : Model d₄) :
    Integrable (fun z => (wt₅) z * (tr₅ u v z)) :=
  fibre_trace_mass hx S k u v (fibre_weighted_residual hx S k u v)
    (fibre_residual_laplacian hx S k u v)

theorem fibre_vanishing_residual (u v : Model d₄) :
    (∑ j, ∫ w, S.weight j j w * Plane.dd
      (Relative.restrict x (residual J₄ (leafLog N₄ hx S j) u v)) w) = 0 := by
  refine Eq.trans ?_ (fibre_vanishing_weight hx S u v)
  refine Finset.sum_congr rfl ?_
  intro j _
  exact green_off ⟨S.weight_smooth j j, S.weight_compact j⟩
    (fun w hw hn => (fibre_off_residual hx S j u v w hw hn).mono fun _ h => h.1)
    (fibre_local_mass hx S j u v).1 (fibre_residual_laplacian hx S j u v)

end

/- The genuine marked stable self-intersection integrates to the deformation trace. -/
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


local notation "K" => prodJ (Hermitian.J d₄)
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "w₄" j:max => leafWeight N₄ hx S j
local notation "sq₄" j:max b:max c:max z:max =>
  twoTwo (hessian K (w₄ j)) (hessian K (w₄ j)) (hor b) (hor c) A₄ B₄ (x, z)


theorem fibre_weighted_differential (u v : Model d₄) (hz : z ≠ 0) :
    2 * π ^ 2 * ((wt₅) z * (sq₄ k u v z)) =
      (wt₅) z * (tr₅ u v z) + 4 * π * ((wt₅) z * Plane.dd (F₄ u v) z) := by
  by_cases h : (wt₅) z = 0
  · simp [h]
  have ht := S.weight_inner k (subset_tsupport _ h)
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le ht)
  have he := fibre_differential hx S k ht
    (fun t hp => hz ((S.patch k).isolated z hd t hp)) u v
  rw [mul_left_comm, he, mul_add, mul_left_comm ((wt₅) z) (4 * π)]
  rfl

theorem fibre_integrable_square (u v : Model d₄) :
    Integrable (fun z => (wt₅) z * (sq₄ k u v z)) := by
  have ha := fibre_integrable_trace hx S k u v
  have hb := (fibre_residual_laplacian hx S k u v).const_mul (4 * π)
  refine ((ha.add hb).const_mul ((2 * π ^ 2)⁻¹)).congr ?_
  filter_upwards [no_origin] with z hz
  rw [Pi.add_apply, ← fibre_weighted_differential hx S k u v hz]
  exact inv_mul_cancel_left₀ (by positivity) _

theorem fibre_integral_square (u v : Model d₄) :
    2 * π ^ 2 * (∫ z, (wt₅) z * (sq₄ k u v z)) =
      (∫ z, (wt₅) z * (tr₅ u v z)) +
      4 * π * (∫ z, (wt₅) z * Plane.dd (F₄ u v) z) := by
  have ha := fibre_integrable_trace hx S k u v
  have hb := (fibre_residual_laplacian hx S k u v).const_mul (4 * π)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha hb]
  exact integral_congr_ae (no_origin.mono fun _ h => fibre_weighted_differential hx S k u v h)

theorem fibre_fibre_trace (u v : Model d₄) :
    2 * π ^ 2 * (∑ j, ∫ z, S.weight j j z * (sq₄ j u v z)) =
      ∑ j, ∫ z, S.weight j j z * traceWedge
        (deformation J₄ (leafLog N₄ hx S j) u (x,z))
        (deformation J₄ (leafLog N₄ hx S j) v (x,z)) := by
  rw [Finset.mul_sum]
  simp_rw [fibre_integral_square hx S _ u v]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, fibre_vanishing_residual hx S u v,
    mul_zero (4 * π : ℝ), add_zero]

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
