import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreExclude
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreFrameSign

/-! Cusp orientation determines the sign of a labelled half-wall inside the native group. -/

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
open WP.Geometry.HyperbolicModel.Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



variable {Γ : SurfaceGroup} {T : CofiniteSurfaceGroup} {k : ℕ} {L : Fin k → ℝ}
  (Q : PeripheralSystem T.val k) (ρ : BorderedWP.MarkedRepresentation Q L)
  (f : Deck T.val ≃* Deck Γ) (hρ : ∀ w, ρ.val.hom w = (f w : PSL2)) (j : Fin k)
  (hj : PositiveParabolicPSL (Q.generator j : PSL2))


include ρ hρ hj in
theorem native_oriented (x : Deck Γ) (X : SL₂) (B : ℝ) (hB : 0 < B) (w : ℍ)
    (t : Bool) (hq : ∀ d : Deck Γ, if t then (X⁻¹ • ((d : PSL2) • w)).re < 0
      else 0 < (X⁻¹ • ((d : PSL2) • w)).re)
    (hn : (π₀ X)⁻¹ * (x : PSL2) * π₀ X = π₀ (Axial.diagonal B))
    (hp : pslConjugateOrInverse (f (Q.generator j)) x) :
    IsConj (f (Q.generator j)) (if t then x⁻¹ else x) := by
  obtain ⟨d,h⟩ := pslConjugate_symm hp
  cases t with
  | false =>
    have h' := h.resolve_right (native_exclude Q ρ f hρ j hj x X B hB w
      (fun g => (show (0 : ℝ) < _ from hq g).le) hn d)
    exact (isConj_iff.mpr ⟨d,h'.symm⟩).symm
  | true =>
    have hX : (π₀ (X * quarterTurn))⁻¹ * (x⁻¹ : Deck Γ).val * π₀ (X * quarterTurn) =
        π₀ (Axial.diagonal B) := by
      have he : π₀ quarterTurn * π₀ (Axial.diagonal B) * (π₀ quarterTurn)⁻¹ =
          (π₀ (Axial.diagonal B))⁻¹ := by
        rw [← map_inv,← map_mul,← map_mul,quarterTurn_conjugate_diagonal,
          ← diagonal_inv,map_inv]
      rw [map_mul,Subgroup.coe_inv]
      calc
        _ = (π₀ quarterTurn)⁻¹ * ((π₀ X)⁻¹ * (x : PSL2) * π₀ X)⁻¹ *
            π₀ quarterTurn := by group
        _ = _ := by rw [hn,← he]; group
    have h' := native_exclude Q ρ f hρ j hj x⁻¹ (X * quarterTurn) B hB w
      (fun g => by
        rw [mul_inv_rev,mul_smul]
        exact (quarterTurn_inv_positive _ (hq g)).le) hX d
    rw [inv_inv] at h'
    exact (isConj_iff.mpr ⟨d,(h.resolve_left h').symm⟩).symm

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
