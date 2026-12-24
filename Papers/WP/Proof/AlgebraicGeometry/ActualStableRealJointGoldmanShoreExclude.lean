import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreStabilizer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndAssembly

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
theorem native_exclude (x : Deck Γ) (X : SL₂) (B : ℝ) (hB : 0 < B) (w : ℍ)
    (hq : ∀ d : Deck Γ, 0 ≤ (X⁻¹ • ((d : PSL2) • w)).re)
    (hn : (π₀ X)⁻¹ * (x : PSL2) * π₀ X = π₀ (Axial.diagonal B))
    (d : Deck Γ) : f (Q.generator j) ≠ d * x⁻¹ * d⁻¹ := by
  intro hr
  obtain ⟨F,hF,he⟩ := ρ.property.marking
  obtain ⟨U,hU⟩ := forward_frame hj
  obtain ⟨V,hV⟩ := QuotientGroup.mk_surjective ((d : PSL2) * π₀ X)
  change π₀ V = (d : PSL2) * π₀ X at hV
  have hh : 0 < -B := by
    refine cusp_cuff_positive Q F hF U V _ hU _ (neg_ne_zero.mpr hB.ne')
      ?_ (F.symm w) ?_
    · intro z
      have hz : (π₀ V)⁻¹ * ρ.val.hom (Q.generator j) =
          π₀ (Axial.diagonal (-B)) * (π₀ V)⁻¹ := by
        rw [hρ,hr,hV,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
          Subgroup.coe_inv,← diagonal_inv,map_inv,← hn]
        group
      rw [he,← diagonal_smul]
      change (π₀ V)⁻¹ • (ρ.val.hom (Q.generator j) • F z) =
        π₀ (Axial.diagonal (-B)) • ((π₀ V)⁻¹ • F z)
      rw [← mul_smul,hz,mul_smul]
    intro g
    rw [he,F.apply_symm_apply,hρ]
    change 0 ≤ ((π₀ V)⁻¹ • ((f g : PSL2) • w)).re
    rw [hV,mul_inv_rev,mul_smul,← mul_smul (d : PSL2)⁻¹]
    exact hq (d⁻¹ * f g)
  exact (neg_pos.mp hh).not_ge hB.le

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
