import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndExclude
import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift

/-! The true left and right companion words have opposite signs in the prescribed axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.Axial
open scoped Pointwise
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {n k : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {a : PSLAxis R.val} {c : CutComponent a} (C : SingleChamber P a c k)

local notation "K" => componentStabilizer a c
local notation "Y" i:max => SingleChamber.f C (PeripheralSystem.generator (SingleChamber.Q C) i)
local notation "b" => SingleChamber.j C

open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.Classification

variable (D : CutSides a)
local notation "X" => CutSides.normalization D
local notation "Hₗ" => componentStabilizer a (CutSides.left D)
local notation "Hᵣ" => componentStabilizer a (CutSides.right D)

theorem chamber_right (U : SingleChamber P a D.right k) :
    IsConj (U.f (U.Q.generator U.j)) (⟨a.deck,D.edgeRight (seamWord D).property⟩ : Hᵣ) := by
  obtain ⟨d,h|h⟩ := U.cuff
  · exact (isConj_iff.mpr ⟨d,Subtype.ext h.symm⟩).symm
  refine (U.exclude ⟨a.deck,D.edgeRight (seamWord D).property⟩ X ?_ (shore_frame D) d h).elim
  intro z hz
  obtain ⟨w,hw,rfl⟩ := D.rightSide hz
  rw [inv_smul_smul]
  exact (show 0 < w.re from hw).le

theorem chamber_left (U : SingleChamber P a D.left k) :
    IsConj (U.f (U.Q.generator U.j))
      ((⟨a.deck,D.edgeLeft (seamWord D).property⟩ : Hₗ)⁻¹) := by
  obtain ⟨d,h|h⟩ := U.cuff
  · let x : Hₗ := ⟨a.deck,D.edgeLeft (seamWord D).property⟩
    refine (U.exclude x⁻¹ (X * quarterTurn) ?_ ?_ d ?_).elim
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := D.leftSide hz
      rw [mul_inv_rev,mul_smul,inv_smul_smul]
      exact (quarterTurn_inv_positive w hw).le
    · change (π₀ (X * quarterTurn))⁻¹ * (a.deck : PSL2)⁻¹ * π₀ (X * quarterTurn) = _
      have hn := congrArg Inv.inv (shore_frame D)
      change ((π₀ X)⁻¹ * (a.deck : PSL2) * π₀ X)⁻¹ = (π₀ (diagonal a.period))⁻¹ at hn
      have ht : π₀ quarterTurn * π₀ (diagonal a.period) * (π₀ quarterTurn)⁻¹ =
          (π₀ (diagonal a.period))⁻¹ := by
        rw [← map_inv,← map_mul,← map_mul,quarterTurn_conjugate_diagonal,
          ← diagonal_inv,map_inv]
      rw [map_mul]
      calc
        _ = (π₀ quarterTurn)⁻¹ * ((π₀ X)⁻¹ * (a.deck : PSL2) * π₀ X)⁻¹ *
            π₀ quarterTurn := by group
        _ = _ := by rw [hn,← ht]; group
    · change (U.f (U.Q.generator U.j)).val = d.val * a.deck⁻¹⁻¹ * d.val⁻¹
      rwa [inv_inv]
  exact (isConj_iff.mpr ⟨d,Subtype.ext h.symm⟩).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
