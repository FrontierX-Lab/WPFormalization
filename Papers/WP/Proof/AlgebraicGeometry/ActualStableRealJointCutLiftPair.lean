import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckActiveFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnSum

/-! Local rotation fields in a physical short-cuff chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
open Boundary
variable {p q : Fin n} {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}


theorem moment_site (hs : 2 < 2 * g + (n - 2))
    {D : ReferencePants (R₀) (P₀) g} {i : I₀} (hi : BasedWaist D i p q)
    (F : ClassicalFNCoordinates D 0) (hx : cuff D i (m x) < turnRadius)
    (hc : ContDiffAt ℝ 1 (coords F ∘ m) x) :
    (fun z => pairMoment p q (forgetMarking (P₀) 0 (m z))) =ᶠ[𝓝 x]
      waistMoment i ∘ (coords F ∘ m) := by
  have he (z) : coords F (m z) (ordered d₀ (.inl i)) = cuff D i (m z) := coords_cuff F _ _
  have hL : ContinuousAt (fun z => cuff D i (m z)) x := by
    simp_rw [← he]
    exact (continuous_apply _).continuousAt.comp hc.continuousAt
  filter_upwards [hL.eventually (gt_mem_nhds hx)] with z hz
  rw [(active_read h hs F hi _ hz).1, Function.comp_apply, waistMoment,
    Function.comp_apply, he]

theorem lift_pair (hs : 2 < 2 * g + (n - 2))
    {D : ReferencePants (R₀) (P₀) g} {i : I₀} (hi : BasedWaist D i p q)
    (F : ClassicalFNCoordinates D 0) (hx : cuff D i (m x) < turnRadius)
    (hc : ContDiffAt ℝ 1 (coords F ∘ m) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w) (hn : liouville Ω ≠ 0) :
    ∃ (τ : V) (c : ℝ → V), c 0 = x ∧ HasDerivAt c τ 0 ∧
      (∀ᶠ t in 𝓝 0, m (c t) = pairTurn h p q t (m x)) ∧
      ∀ v, Ω ![τ, v] = -fderiv ℝ (fun z => pairMoment p q (forgetMarking (P₀) 0 (m z))) x v := by
  obtain ⟨τ, c, hz, hd, ht, ha⟩ := lift_turn hc (cuff_rank F hc _ he hn) i
  refine ⟨τ, c, hz, hd, ?_, ?_⟩
  · filter_upwards [ht] with t h₁
    apply (coords_measurable F).injective
    rw [pairTurn_eq h hs F hi _ hx, turn_in_chart]
    exact h₁
  intro v
  let A := fderiv ℝ (coords F ∘ m) x
  rw [pull_waist F hc Ω he, (moment_site h hs hi F hx hc).fderiv_eq,
    fderiv_comp x (moment_deriv i _).differentiableAt (hc.differentiableAt one_ne_zero)]
  change waistForm d₀ (A ∘ ![τ, v]) = _
  rw [show A ∘ ![τ, v] = ![A τ, A v] by funext j; fin_cases j <;> rfl]
  have hb : A τ = generatorAt i (coords F (m x)) := ha
  rw [hb, generatorAt_apply, moment_contraction]
  rfl

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
