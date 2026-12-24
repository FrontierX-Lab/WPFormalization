import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralResidualCancel

/-! Local integrability of the quadratic differential from its diagonal energy. -/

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
open Physical.Liouville Moving.FibreIntegral Metric
variable {qₙ : ℕ}
local notation "h₄" => (Surface.Sphere.Universal.stable_count qₙ)
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedSphereMetric h₄)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 ((qₙ + 3) + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (Surface.Sphere.Universal.stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (Surface.Sphere.Universal.stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (Surface.Sphere.Universal.stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (Surface.Sphere.Universal.stable_count qₙ)) ((domains
      (Surface.Sphere.Universal.stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)


open Physical.Liouville.Puncture
local notation "J₄" => Hermitian.J d₄
local notation "φ₄" => leafLog N₄ hx S k
local notation "F₄" b:max c:max => Relative.restrict x (residual J₄ φ₄ b c)
local notation "o" => (x, (0 : ℂ))
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)


local notation "tr₅" b:max c:max z:max =>
  traceWedge (deformation J₄ φ₄ b (x, z)) (deformation J₄ φ₄ c (x, z))
local notation "wt₅" => S.weight k k


theorem fourth_quadratic_integrable (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 =
  (Y).prestable.marks t)
    (u : Model d₄) :
    ∃ r > 0, IntegrableOn (fun z : ℂ =>
      Real.exp (φ₄ (x, z)) * ‖tangent J₄ φ₄ u (x, z)‖) (ball (0 : ℂ) r) := by
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t ht
  have hc := centred_cusp N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he
  have hm := scale_comparison hc.self_of_nhds
  have hi := fourth_integrable_trace hx S k u (J₄ u)
  refine dominated_mass (add_mass inverse_scale ⟨1, one_pos, hi.integrableOn⟩) ?_
  filter_upwards [hm, S.weight_one k ht, ball_mem_nhds (0 : ℂ) (S.disk k).small.pos]
    with z hz' hw hh hn
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hh)
  have ho' : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t :=
    fun j h => hn ((S.patch k).isolated _ hd j h)
  constructor
  · have h₀ : ∀ᶠ p in 𝓝 (x, z), offSection hx S k p :=
      eventually_all.mpr fun j => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd j (ho' j)
    have hs := h₀.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
      (fun _ _ _ => rfl) hh)
    obtain ⟨f, hf, hg⟩ := extend_germ (hs.mono fun _ h => h.1)
    have hv : asComplex f =ᶠ[𝓝 (x, z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
    have hm' : tangent J₄ f u =ᶠ[𝓝 (x, z)] tangent J₄ φ₄ u := mu_germ hv Z₄ (basePair J₄ u)
    have hu := (tangent_smooth J₄ hf u).continuous.continuousAt.congr hm'
    have hp := (continuousAt_const (y := x)).prodMk (continuousAt_id (x := z))
    exact (hs.self_of_nhds.1.continuousAt.comp hp).rexp.mul (hu.comp hp).norm
  have h' : Real.exp (φ₄ (x, z)) ≤ (radialScale z)⁻¹ := by
    simpa only [centredLog, hz, zero_add, hn, ↓reduceIte] using (hz' hn).2.1
  rw [hw, Pi.one_apply, one_mul, fourth_diagonal hx S k hh ho' u, Complex.normSq_eq_norm_sq,
    Real.norm_of_nonneg (by positivity)]
  have hb : ∀ a : ℝ, a ≤ 1 + 4 * a ^ 2 := fun a => by nlinarith [sq_nonneg (a - 1)]
  refine (mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le).trans ?_
  rw [mul_add, mul_one, ← mul_assoc, mul_comm _ 4]
  exact add_le_add_left h' _

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
