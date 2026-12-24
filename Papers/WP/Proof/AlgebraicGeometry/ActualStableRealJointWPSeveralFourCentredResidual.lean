import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSeveralFourTranslation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafCentredMetric


/-! The residual at a moving cusp can be computed in the centered coordinates. -/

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

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


theorem fourth_residual_centred (σ : Model d₄ → ℂ)
    (ha : AnalyticAt ℂ σ x) (hz : σ x = 0)
    (ho : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 ≠ σ p.1 → offSection hx S k p)
    (u v : Model d₄) :
    ∀ᶠ w : ℂ in 𝓝 0, w ≠ 0 → residual J₄ φ₄ u v (x, w) =
      residual J₄ (centredLog N₄ hx S k σ) u v (x, w) := by
  have h₀ : (0 : ℂ) ∈ ball 0 (S.disk k).small.r := mem_ball_self (S.disk k).small.pos
  have hm := centred_metric N₄ U₄ hx S k σ ha hz ho (fun _ _ _ => rfl)
  have hn := leaf_regular_near N₄ U₄ hx S k (fun _ _ _ => rfl) h₀
  have ht : Tendsto (fun t : ℂ => (x, t)) (𝓝 0) (𝓝 (x, (0 : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hm.eventually_nhds, ht.eventually hn.eventually_nhds,
    ht.eventually ho.eventually_nhds] with w hw hw' hq hne
  have he : ∀ᶠ p in 𝓝 (x, w), p.2 ≠ 0 :=
    (continuous_snd.tendsto (x, w)).eventually (isOpen_compl_singleton.eventually_mem
      (show w ∈ ({0} : Set ℂ)ᶜ from hne))
  have h' : ∀ᶠ p in 𝓝 (x, w), p.2 ≠ σ p.1 := by
    have hh : ContinuousAt (fun t : B => t.2 - σ t.1) (x, w) :=
      continuousAt_snd.sub (ha.continuousAt.comp continuousAt_fst)
    exact (hh.eventually_ne (sub_ne_zero.mpr (show w ≠ σ x by rwa [hz]))).mono
      fun _ h => sub_ne_zero.mp h
  have hg := (h'.mp hq).eventually_nhds.mp hw'
  have hs := he.mp hw
  have hf := hs.mono fun _ h => h.1
  symm
  apply residual_shift ha hz hf (hg.mono fun _ h => h.1) _ hg.self_of_nhds.2
  · filter_upwards [he] with p hp
    rw [centredLog, ite_eq_right hp]
    rfl
  refine ⟨hf.mono fun _ h => asComplex_smooth h,
    Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
  filter_upwards [hf.eventually_nhds, hs] with y hy hy'
  exact frozen_identity hy hy'.2.choose_spec

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
