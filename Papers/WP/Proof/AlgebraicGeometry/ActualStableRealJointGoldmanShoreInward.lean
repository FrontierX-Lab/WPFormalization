import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleChambers
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPantsPeripheral

/-! Detect the geometric side of a translated cuff by the inward axial direction. -/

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
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicBoundary
open WP.V5.Stage1.BoundaryPrimitive
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



def Inward (x : PSL2) (z : ℍ) : Prop :=
  ∃ (A : SL₂) (s : ℝ), 0 < s ∧ 0 < (A⁻¹ • z).re ∧
    (π₀ A)⁻¹ * x * π₀ A = π₀ (Axial.diagonal s)

theorem inward_signed {x : PSL2} {z : ℍ} {X : SL₂} {B : ℝ} (hB : 0 < B)
    (hn : (π₀ X)⁻¹ * x * π₀ X = π₀ (Axial.diagonal B))
    (t : Bool) (hq : if t then (X⁻¹ • z).re < 0 else 0 < (X⁻¹ • z).re) :
    Inward (if t then x⁻¹ else x) z := by
  cases t with
  | false => exact ⟨X,B,hB,hq,hn⟩
  | true =>
    refine ⟨X * quarterTurn,B,hB,?_,?_⟩
    · rw [mul_inv_rev,mul_smul]
      exact quarterTurn_inv_positive _ hq
    change _ * x⁻¹ * _ = _
    have ht : π₀ quarterTurn * π₀ (Axial.diagonal B) * (π₀ quarterTurn)⁻¹ =
        (π₀ (Axial.diagonal B))⁻¹ := by
      rw [← map_inv,← map_mul,← map_mul,quarterTurn_conjugate_diagonal,
        ← diagonal_inv,map_inv]
    rw [map_mul]
    calc
      _ = (π₀ quarterTurn)⁻¹ * ((π₀ X)⁻¹ * x * π₀ X)⁻¹ * π₀ quarterTurn := by group
      _ = _ := by rw [hn,← ht]; group

theorem Inward.move {x : PSL2} {z : ℍ} (h : Inward x z) (d : PSL2) :
    Inward (d * x * d⁻¹) (d • z) := by
  obtain ⟨A,s,hs,hz,he⟩ := h
  obtain ⟨V,hV⟩ := QuotientGroup.mk_surjective d
  change π₀ V = d at hV
  subst d
  refine ⟨V * A,s,hs,?_,?_⟩
  · change 0 < ((V * A)⁻¹ • (V • z)).re
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
    exact hz
  rw [map_mul,← he]
  group

theorem Inward.not_inverse {x : PSL2} {z : ℍ} (h : Inward x z) : ¬ Inward x⁻¹ z := by
  rintro ⟨Q,t,ht,hQ,hq⟩
  obtain ⟨P,s,hs,hP,hp⟩ := h
  let D := (P * quarterTurn)⁻¹ * Q
  have hd : π₀ (Axial.diagonal s) = π₀ (D * Axial.diagonal t * D⁻¹) := by
    have he : π₀ ((P * quarterTurn) * Axial.diagonal s * (P * quarterTurn)⁻¹) = x⁻¹ := by
      rw [quarterTurn_frameTranslation,map_inv,map_mul,map_mul,map_inv,← hp]
      group
    rw [map_mul,map_mul,map_inv,← hq,← he]
    simp only [D,map_mul,map_inv]
    group
  obtain ⟨_,ha,hb⟩ := projective_axial_frame_diagonal s t hs ht D hd
  have hD := (diagonal_positive_re_iff D ha hb _).mpr hQ
  change 0 < (((P * quarterTurn)⁻¹ * Q) • (Q⁻¹ • z)).re at hD
  rw [mul_smul,smul_inv_smul,mul_inv_rev,mul_smul] at hD
  have h00 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
  have h11 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
  obtain ⟨h,hp⟩ := antidiagonal_re quarterTurn⁻¹ h00 h11 (P⁻¹ • z)
  rw [h] at hD
  exact hD.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.le) hp.le)

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
