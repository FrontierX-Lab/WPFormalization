import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseFinite

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}
variable {S : Finset (TurnAtlas.Index T)}

theorem total_derivative (hm : Represented m x) (ha : ∀ᶠ y in 𝓝 x, Active h p q (m y))
    (he : ∀ᶠ y in 𝓝 x, T.inBand S (m y)) (v : V) :
    ∑ i ∈ S, fderiv ℝ (T.rho i ∘ m) x v = 0 := by
  have hs : HasFDerivAt (fun y => ∑ i ∈ S, T.rho i (m y))
      (∑ i ∈ S, fderiv ℝ (T.rho i ∘ m) x) x :=
    HasFDerivAt.fun_sum (A := fun i => T.rho i ∘ m) fun i _ =>
      ((T.rho_regular i hm ha.self_of_nhds).differentiableAt one_ne_zero).hasFDerivAt
  have ht : (fun y => ∑ i ∈ S, T.rho i (m y)) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
    (he.and ha).mono fun _ hy => T.rho_sum hy.1 hy.2
  have hz := hs.unique ((hasFDerivAt_const (𝕜 := ℝ) 1 x).congr_of_eventuallyEq ht)
  rw [← sum_apply,hz]
  rfl

def lead (m : V → X₀) (x v : V) (i : I) :=
  T.w i (m x) * deriv turnStep (T.f i (m x)) * fderiv ℝ (T.f i ∘ m) x v

def trail (m : V → X₀) (x v : V) (i : I) :=
  T.w i (m x) * deriv turnStep (T.f i (m x) - 1) * fderiv ℝ (T.f i ∘ m) x v

theorem edges_off (he : T.inBand S (m x)) (v : V) (i : I) (hi : i ∉ S) :
    T.lead m x v i = 0 ∧ T.trail m x v i = 0 := by
  rcases he i hi with h₀|h₀
  · simp [lead,trail,h₀]
  have hl : T.f i (m x) ∉ Icc (-1) 0 :=
    fun hz => h₀ ⟨hz.1,hz.2.trans zero_le_one⟩
  have hr : T.f i (m x) - 1 ∉ Icc (-1) 0 := by
    intro hz
    exact h₀ ⟨by linarith [hz.1],by linarith [hz.2]⟩
  simp [lead,trail,turnStep_flat hl,turnStep_flat hr]

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
