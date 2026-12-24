import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralResidualRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMassSupport

/-! Local integrability of the marked genus-zero residual, including all moving sections. -/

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


theorem fourth_local_mass (b c : Model d₄) :
    (∃ t > 0, IntegrableOn (fun z => (radialScale z)⁻¹ * (F₄ b c) z) (ball (0 : ℂ) t)) ∧
    (∃ t > 0, IntegrableOn (fun z => Real.exp (φ₄ (x, z)) * (F₄ b c) z) (ball (0 : ℂ) t)) := by
  by_cases hm : ∀ t, (S.disk k).point 0 ≠ (Y).prestable.marks t
  · have h := fourth_smooth_residual hx S k (mem_ball_self (S.disk k).small.pos) hm b c
    exact mass_regular (h.mono fun _ hp => hp.1.continuousAt)
      (h.mono fun _ hp => hp.2.continuousAt)
  push Not at hm
  obtain ⟨t, hm⟩ := hm
  obtain ⟨σ, ha, hz, he, ho⟩ := leaf_section hx S k t hm
  let u := centredLog N₄ hx S k σ
  have hc := centred_cusp N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl) t he
  have hd := centred_metric N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  have h : ∀ᶠ p in 𝓝 (o), p.2 ≠ 0 →
      ContDiffAt ℝ ∞ u p ∧ Equation Z₄ (asComplex u) p := by
    filter_upwards [hd.eventually_nhds] with p hp hn
    have hi : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
      (continuous_snd.tendsto p).eventually (eventually_ne_nhds hn)
    have hs := hi.mp hp
    have ht := hs.mono fun _ h => h.1
    refine ⟨ht.self_of_nhds, ht.mono fun _ h => asComplex_smooth h, Eventually.of_forall
      (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [ht.eventually_nhds, hs] with y hy hy'
    exact frozen_identity hy hy'.2.choose_spec
  obtain ⟨R, hR, hu, hD⟩ := cusp_radii (u := u) hc h
  obtain ⟨hi, hj⟩ := residual_mass J₄ hR hu hD b c
  have hs := fourth_residual_centred hx S k σ ha hz ho b c
  refine ⟨mass_congr hi ?_, mass_congr hj ?_⟩
  · filter_upwards [hs] with z he' hn
    exact congrArg ((radialScale z)⁻¹ * ·) (he' hn)
  filter_upwards [hs] with z he' hn
  have hφ : u (x,z) = φ₄ (x,z) := by
    simp [u, centredLog, hz, hn]
  rw [hφ, ← he' hn]
  rfl

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
