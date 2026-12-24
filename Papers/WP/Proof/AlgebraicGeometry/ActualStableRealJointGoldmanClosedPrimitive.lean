import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueJumpSmooth

/-! Smooth equivariant scalar primitives on every adjacent chamber of a closed cut. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function

variable {R T : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
  (U V : Deck R.val → Mat)
  (m : Deck T.val ≃* Deck R.val)
local notation "Word" => Deck T.val
local notation "pullCup" => fun a b => cup ρ U V (m a) (m b)

theorem pull_closed (hu : Cocycle ρ U) (hv : Cocycle ρ V) (a b d : Word) :
    barBoundary (pullCup) a b d = 0 := by
  simp only [barBoundary,map_mul]
  exact cup_closed hu hv (m a) (m b) (m d)

variable {D : Set ℂ} {δ : Deck T.val → ℂ → ℂ} {w : ℂ → ℝ}
  (h : Weighted.Action D δ) (hw : Weighted.Weight D δ w)
  (H : ℂ → Mat) (hH : ∀ z ∈ D, ContDiffAt ℝ ∞ H z)
  (hV : ∀ (a : Deck T.val) z, z ∈ D →
    H (δ a z) = V (m a) + act (ρ.val.hom (m a)) (H z))

include h hw hH hV in
theorem chamber_scalar (hu : Cocycle ρ U) (hv : Cocycle ρ V)
    (Z : Set ℍ → Word → ℝ) :
    ∃ φ : Set ℍ → ℂ → ℝ, (∀ A z, z ∈ D → ContDiffAt ℝ ∞ (φ A) z) ∧
      ∀ A, (∀ d : Word, Regional (pullCup) (d • A) Z) →
        ∀ a : Word, ∃ r : ℝ, (a • A = A → r = Z A a) ∧ ∀ z ∈ D,
          φ (a • A) (δ a z) = trace (U (m a)) (act (ρ.val.hom (m a)) (H z)) - r + φ A z := by
  obtain ⟨q,hq,hq'⟩ := chamber_arrows (pullCup) (pull_closed ρ U V m hu hv) Z
  let J (A : Set ℍ) (a : Word) (z : ℂ) :=
    trace (U (m a)) (act (ρ.val.hom (m a)) (H z)) - q A a
  have hs (A : Set ℍ) (a : Word) (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ (J A a) z :=
    traceJump_smooth (hH z hz) ρ U (fun _ => q A a) (m a)
  obtain ⟨φ,hφ,he⟩ := h.scalar hw J hs
  refine ⟨φ,hφ,fun A hA a => ⟨q A a,hq A a (by simpa using hA 1),he A ?_ a⟩⟩
  intro b d z hz
  have ht := hq' A hA b d
  simp only [cup] at ht
  simp only [J,hV d z hz,map_mul,hu (m b) (m d),act_mul,map_add]
  rw [trace_comm (_ + _),trace_add,trace_comm _ (U (m b)),trace_act,
    trace_comm _ (U (m d)),trace_add,ht]
  ring

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
