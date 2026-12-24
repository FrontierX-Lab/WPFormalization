import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnSum

/-! A simultaneous lift of any waist rotation in the regular physical chart. -/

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



open Weak
variable {D : ReferencePants (actualWPReference g n h) (actualWPPeripheral g n h) g}

theorem transfer_lift (F : ClassicalFNCoordinates D 0)
    (hc : ContDiffAt ℝ 1 (coords F ∘ m) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w) (hn : liouville Ω ≠ 0)
    (i : I₀) (l : V → ℝ) (hl : l =ᶠ[𝓝 x] cuff D i ∘ m)
    (τ : V) (hτ : ∀ v, Ω ![τ, v] = -(l x * fderiv ℝ l x v)) (B : ClassicalFNCoordinates D 0) :
    (∀ k, fderiv ℝ (cuff D k ∘ m) x τ = 0) ∧
    ∃ c : ℝ → V, c 0 = x ∧ HasDerivAt c τ 0 ∧
      (∀ᶠ s in 𝓝 0, m (c s) = waistTurn B i s (m x)) := by
  obtain ⟨u,_,_,hu,h⟩ := common_lift h F hc Ω he hn i l hl
  obtain rfl : τ = u := vector_unique Ω hn fun v => (hτ v).trans (hu v).symm
  obtain ⟨ha,c,hc',hd,ht⟩ := h D F i hc he hl
  exact ⟨ha,c,hc',hd,ht.mono fun s hs => hs.trans (waistTurn_change F B i s _)⟩

theorem along_waist (F : ClassicalFNCoordinates D 0) (i : I₀)
    {τ : V} {c : ℝ → V} (hz : c 0 = x) (hd : HasDerivAt c τ 0)
    (ht : ∀ᶠ t in 𝓝 0, m (c t) = waistTurn F i t (m x))
    (u : X₀ → ℝ) (hu : ContDiffAt ℝ 1 (u ∘ m) x)
    (hs : ∀ᶠ t in 𝓝 0, u (waistTurn F i t (m x)) = u (m x)) :
    fderiv ℝ (u ∘ m) x τ = 0 := by
  have hf : HasFDerivAt (u ∘ m) (fderiv ℝ (u ∘ m) x) (c 0) := by
    rw [hz]
    exact (hu.differentiableAt one_ne_zero).hasFDerivAt
  refine (hf.comp_hasDerivAt 0 hd).unique
    ((hasDerivAt_const (0 : ℝ) (u (m x))).congr_of_eventuallyEq ?_)
  filter_upwards [ht,hs] with t h₁ h₂ using (congrArg u h₁).trans h₂

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
