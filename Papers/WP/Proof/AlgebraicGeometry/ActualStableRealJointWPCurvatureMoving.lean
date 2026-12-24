import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureTransfer

/-! The cotangent square as a holomorphic factor divided by the vertical area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere.Universal

variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
local notation "C₄" => StableMarkedCurveFamily K₀ 0 (qₙ + 3)
local notation "R₀" x:max => retainedCurve h₄ x
open Physical Pieces
open scoped Real

variable {T : StableMarkedCurveFamily K₀ 0 (qₙ + 3)} [Smooth T.prestable.projection]
    {C : StableMarkedCurveFamily K₀ 0 (qₙ + 4)} [Smooth C.prestable.projection]
    (U : UniformizesCurves (stable_count qₙ))
    (α : retainedCurve (stable_count qₙ) C ⟶ T) (A : AtMark C)
    (D : Disk T.prestable.projection) {x : ℂ}

def MovesMark (p : Point T.prestable.curve) (u : ℂ) : Prop :=
  ∃ (G : C₅) (_ : Smooth G.prestable.projection) (f : R₀ G ⟶ T),
    marked h₅ (3 : Fin (qₙ + 4)) = loc h₅ G false u ∧ G.prestable.marks 0 ≫ f.iso.hom = p

theorem moving_weight (r : unit K₀ ≅ markedCotangent C 0)
    (δ : OpenPartialHomeomorph ℂ ℂ) (hz : x ∈ δ.source)
    (hδ : AnalyticAt ℂ δ x) (hδ' : AnalyticAt ℂ δ.symm (δ x)) (hn : deriv δ x ≠ 0)
    (hx : δ x ∈ ball 0 D.r) (ho : ∀ i, D.point (δ x) ≠ T.prestable.marks i)
    (hα : C.prestable.marks 0 ≫ α.iso.hom = D.point (δ x))
    {u : ℂ → ℂ} (hu : AnalyticAt ℂ u x) (hu' : marked h₅ (3 : Fin (qₙ + 4)) = loc h₅ C false (u x))
    (hm : ∀ᶠ w in 𝓝 x, MovesMark (T := T) (D.point (δ w)) (u w)) :
    cotangentWeight h₄ U (F := C) r =
      Complex.normSq (deriv u x / (normalizedScale C r * (u x - 1))) /
      (2 * Real.exp (hyperbolicLog h₄ U D (δ x) + Real.log (Complex.normSq (deriv δ x)))) := by
  obtain ⟨A, y, t, h₀, ht, hf, hp⟩ := normalizedScale_spec C r
  obtain ⟨η, hη, he, hη', ha, hv⟩ := move_transfer U α A D hx ho hα
  have he' : η (t 0) = δ x := by rw [h₀, he]
  let l := δ.symm ∘ η ∘ t
  have hl : AnalyticAt ℂ l 0 :=
    (show AnalyticAt ℂ δ.symm ((η ∘ t) 0) by rwa [Function.comp_apply, he']).comp
      ((show AnalyticAt ℂ η (t 0) by rwa [h₀]).comp ht)
  have hl₀ : l 0 = x := (congrArg δ.symm he').trans (δ.left_inv hz)
  have hm' : Tendsto l (𝓝 0) (𝓝 x) := hl₀ ▸ hl.continuousAt.tendsto
  have hr' : Tendsto (η ∘ t) (𝓝 0) (𝓝 (δ x)) := by
    rw [← he']
    exact ((show AnalyticAt ℂ η (t 0) by rwa [h₀]).comp ht).continuousAt.tendsto
  have hg : δ ∘ l =ᶠ[𝓝 0] η ∘ t :=
    hr'.eventually (δ.eventually_right_inverse (δ.map_source hz))
  have h₁ : deriv δ x * deriv l 0 = deriv η 0 * deriv t 0 := by
    have h := hg.deriv_eq
    have hδ₀ : DifferentiableAt ℂ δ (l 0) := by rw [hl₀]; exact hδ.differentiableAt
    have hη₀ : DifferentiableAt ℂ η (t 0) := by rw [h₀]; exact hη.differentiableAt
    rwa [deriv_comp 0 hδ₀ hl.differentiableAt, deriv_comp 0 hη₀ ht.differentiableAt,
      hl₀, h₀] at h
  rw [any_weight h₄ U U r A y, AtMark.weight]
  refine moving_scalar (moving_deriv hu hl hl₀ ?_) h₁ hf (normalizedScale_ne C r)
    (sphere_ne_one hu') hn hη' ha
  have ht' : Tendsto t (𝓝 0) (𝓝 0) := by
    simpa only [h₀] using ht.continuousAt.tendsto
  filter_upwards [hm'.eventually hm, hp, ht'.eventually hv, hg] with s hs hs' hq hg'
  obtain ⟨G, hG, f, hu'', hG'⟩ := hs
  refine sphere_over f α hu'' hu' ?_
  change δ (l s) = η (t s) at hg'
  rw [hG', hg', ← hq, hs']

end Sphere.Universal
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
