import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStrip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedModuli

/-! Read the actual pair moment and Hamiltonian contraction on the active waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open _root_.AlgebraicGeometry Physical.Holonomy Physical.Holonomy.Goldman
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open scoped MatrixGroups Matrix.Norms.Elementwise
local notation "W" => Deck (Subtype.val (actualWPReference g (n + 1) hr₁))
local notation "SL₂" => SL(2, ℝ)

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow (stable_succ hr) i x)

theorem flow_moment :
    K.moment i =ᶠ[𝓝 x] (fun y => pairMoment 0 t.succ (toModuli (flow.f y))) := by
  filter_upwards [flow.target, (smooth_open hr₁ i).eventually_mem flow.valid] with y hy hs
  obtain ⟨h, _, he, _⟩ := hy
  obtain ⟨ρ, hρ, hp⟩ := K.reads _ h
  have ht := Surface.UniformizedBy.unique hr₁ _ _ hρ he
  rw [← ht, ← hp]
  exact congrArg (pairMoment 0 t.succ)
    (K.J.point_eq hr₁ (sectionFN (F₁) K.waist) K.O hs)

theorem waist_read (hx : x ∈ K.strip i) :
    ∃ (d : W) (A : SL₂), NormalizesImageAxis (flow.f x).val d A ∧
      K.moment i =ᶠ[𝓝 x] (fun y => physicalLength ((flow.f y).val.hom d) ^ 2 / 2) := by
  have h := K.strip_active i hx
  have he := K.flow_moment flow
  rw [he.self_of_nhds] at h
  obtain ⟨D, F, j, _, _, hm⟩ := active_model hr₁ K.stable
    (Fin.succ_ne_zero t).symm (toMarkedClass (flow.f x)) h
  obtain ⟨q, _, hq⟩ := (flow.regular _).frame (axial F (flow.f x) j)
  refine ⟨(D.axis j).deck, q x, hq.self_of_nhds, ?_⟩
  have hc : ContinuousAt (fun y => toMarkedClass (flow.f y)) x :=
    continuous_quot_mk.continuousAt.comp flow.regular.continuous
  filter_upwards [he, hc.eventually hm] with y ha hb
  rw [ha]
  exact hb.2.2.1.trans (by rw [← chart_length F, F.actualLength])

theorem strip_period (hc : Surface.Path.MarkedFlow.Control hr₁ i flow)
    (hx : x ∈ K.strip i) (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0) :
    ∃ (τ : V) (d : W) (A : SL₂), K.connection i x ![τ] = 1 ∧
      (∀ v, K.bending i x ![τ, v] = 0) ∧
      (∀ v, K.N.metrics.curvature 0 i x ![τ, v] = -fderiv ℝ (K.moment i) x v) ∧
      NormalizesImageAxis (flow.f x).val d A ∧
      K.moment i x = physicalLength ((flow.f x).val.hom d) ^ 2 / 2 ∧
      ∀ (γ : ℝ → ℂ), ContDiff ℝ 1 γ → (∀ r, γ r ∈ Metric.ball (0 : ℂ) 1) →
      ∀ b : ℝ, γ b = flow.deck d (γ 0) → ∀ v,
        K.N.metrics.curvature 0 i x ![τ, v] = -physicalLength ((flow.f x).val.hom d) *
          ∫ r in (0 : ℝ)..b,
            trace (generator A) (fderiv ℝ (flow.Z hc v) (γ r) (deriv γ r)) := by
  obtain ⟨τ, hτ, hb, hQ⟩ := K.regular_turn i hx.1.2 hn (hx.2.trans (half_lt_self K.positive))
  obtain ⟨d, A, ha, he⟩ := K.waist_read flow hx
  refine ⟨τ, d, A, hτ, hb, hQ, ha, he.self_of_nhds, fun γ hg hd b hγ v => ?_⟩
  have hl := ((flow.regular d).length
    (axial_of_frame _ A ha.1 ha.2)).differentiableAt one_ne_zero
  have hh (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
    convert ((hasDerivAt_id' r).pow 2).div_const 2 using 1
    norm_num
  have hd' := ((hh _).comp_hasFDerivAt x hl.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd'
  rw [flow.length_period hc v d A ha hg hd hγ, hQ, he.fderiv_eq, hd']
  simp

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
