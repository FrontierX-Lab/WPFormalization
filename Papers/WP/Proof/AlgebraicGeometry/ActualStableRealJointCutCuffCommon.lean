import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffRigid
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

theorem common_lift (F : ClassicalFNCoordinates D 0)
    (hc : ContDiffAt ℝ 1 (coords F ∘ m) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w) (hn : liouville Ω ≠ 0)
    (i : I₀) (l : V → ℝ) (hl : l =ᶠ[𝓝 x] cuff D i ∘ m) :
    ∃ τ : V, τ ≠ 0 ∧ fderiv ℝ l x τ = 0 ∧
      (∀ v, Ω ![τ, v] = -(l x * fderiv ℝ l x v)) ∧
      ∀ (A : ReferencePants (R₀) (P₀) g) (B : ClassicalFNCoordinates A 0) (j : I₀),
        ContDiffAt ℝ 1 (coords B ∘ m) x →
        (∀ v w, Ω ![v, w] = cuffPairing B m x v w) →
        l =ᶠ[𝓝 x] cuff A j ∘ m →
        (∀ k, fderiv ℝ (cuff A k ∘ m) x τ = 0) ∧
        ∃ c : ℝ → V, c 0 = x ∧ HasDerivAt c τ 0 ∧
          (∀ᶠ s in 𝓝 0, m (c s) = waistTurn B j s (m x)) := by
  obtain ⟨τ,_,hτ,_,_,_,hv,hw⟩ := lift_waist h F hc Ω he hn i
  have hd (v) : Ω ![τ, v] = -(l x * fderiv ℝ l x v) := by
    rw [hl.fderiv_eq,hl.self_of_nhds]; exact hw v
  refine ⟨τ,hτ,by rw [hl.fderiv_eq]; exact hv i,hd,?_⟩
  intro A B j hb hB hj
  obtain ⟨u,c,_,hz,hc',ht,hv',hw'⟩ := lift_waist h B hb Ω hB hn j
  have hu : τ = u := by
    refine vector_unique Ω hn fun v => ?_
    rw [hd,hj.fderiv_eq,hj.self_of_nhds]
    exact (hw' v).symm
  exact hu.symm ▸ (show (∀ k, fderiv ℝ (cuff A k ∘ m) x u = 0) ∧
      ∃ c : ℝ → V, c 0 = x ∧ HasDerivAt c u 0 ∧
        (∀ᶠ s in 𝓝 0, m (c s) = waistTurn B j s (m x)) from ⟨hv',c,hz,hc',ht⟩)

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
