import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistRatioError

/-! The logarithmic derivative error on an actual controlled waist slice. -/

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

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing

local notation "Jv" v:max => SmoothCurves.rotation d₀ v

open Set

open scoped Real
local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_error_slice (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : MarkedFlow.Control hr₁ i flow) {d : W} {A T : SL(2, ℝ)}
    (ha : NormalizesImageAxis (flow.f x).val d A)
    (hp : ∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (hs : physicalLength ((flow.f x).val.hom d) < 1 / 4)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (hd : ∀ u : ℍ, diskRead T (Axial.diagonal (physicalLength ((flow.f x).val.hom d)) • u) =
      flow.deck d (diskRead T u))
    (hm : ∀ v, fderiv ℝ (K.moment i) x v =
      physicalLength ((flow.f x).val.hom d) *
        (∫ s in (0 : ℝ)..physicalLength ((flow.f x).val.hom d), 2 * (flow.waistLogQ T v s).re))
    (v : V) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 16) :
    let L := physicalLength ((flow.f x).val.hom d)
    ∃ u ∈ Icc (-σ) σ, ∀ (k : ℤ) (e : ℂ) (E : ℝ) (h : ℝ → ℂ),
      (k = 1 ∨ k = -1) → E ≤ 1 → ContinuousOn h (Icc 0 L) →
      (∀ s ∈ Icc (0 : ℝ) L, L * ‖h s - k * τ / L‖ ≤ E) →
      (fderiv ℝ (K.moment i) x v -
        2 * (∫ s in (0 : ℝ)..L, k * (τ + e) / h s * flow.waistLineQ T v u s).re) ^ 2 ≤
        L ^ 3 * (E + ‖e‖) ^ 2 * (2 * σ)⁻¹ * K.N.metrics.curvature 0 i x ![v, Jv v] := by
  intro L
  obtain ⟨u,hu,hq,he⟩ := K.waist_narrow_slice flow hK hN hc ha hp hs ht hd v hσ hσ'
  refine ⟨u,hu,?_⟩
  intro k e E h hk hE hh hb
  rw [hm v,intervalIntegral.integral_const_mul,hq,← intervalIntegral.integral_const_mul]
  have hL : 0 < L := ha.1
  refine (waist_ratio_error hL hk hE hh (flow.waist_line_continuous hc ht v u) hb e).trans ?_
  rw [mul_assoc _ ((2 * σ)⁻¹)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
