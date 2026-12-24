import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedTrace

/-! Choose a unit cusp frame on the mixed surface, retaining both orientations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

variable {n : ℕ} {R : CofiniteSurfaceGroup} {Q : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation Q L)

local notation "Λ" => BorderedWP.markedImage ρ
local notation "Δ" => linearGroup Λ
local notation "C" => classicalLift (Deck Λ) (And.right (Subtype.property Λ))
local notation "SL₂" => SL(2, ℝ)

local notation "pr" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

theorem oriented {a : PSL2} (h : IsParabolicPSL a) :
    PositiveParabolicPSL a ∨ PositiveParabolicPSL a⁻¹ := by
  obtain ⟨U,_,hU⟩ := actual_parabolic_unit_frame_continuous_locally
    (A := fun _ : Unit => a) (x := ()) continuousAt_const (fun _ => h)
  obtain ⟨e,he,hE⟩ := hU.self_of_nhds
  have he' : e = 1 ∨ e = -1 := sq_eq_one_iff.mp (by rw [← sq_abs e,he,one_pow])
  rcases he' with rfl | rfl
  · exact .inl (isConj_iff.mpr ⟨pr (U ()),hE.symm⟩)
  right
  have hu : (unipotent (-1))⁻¹ = unipotent 1 := by
    apply Subtype.ext
    change Matrix.adjugate (unipotent (-1)).val = (unipotent 1).val
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, unipotent]
  apply isConj_iff.mpr
  refine ⟨pr (U ()),?_⟩
  have hQ : (pr (unipotent (-1)))⁻¹ = pr (unipotent 1) :=
    ((pr).map_inv _).symm.trans (congrArg pr hu)
  rw [hE,mul_inv_rev,mul_inv_rev,inv_inv,hQ,mul_assoc]

theorem read_or_inverse {a : Δ} (ha : a ∈ primitiveParabolics Δ) :
    (∃ U : SL₂, Reads U a (unipotent 1)) ∨
    (∃ U : SL₂, Reads U a⁻¹ (unipotent 1)) := by
  have h : IsParabolicPSL (pr (a : SL₂)) := by
    apply Eq.mpr (congrArg IsParabolicPSL ((C).projects a))
    exact (Developing.parabolic_lift_iff Λ (C) _).mpr ⟨ha.1,ha.2.1⟩
  rcases oriented h with h|h
  · exact .inl (positiveParabolicPSL_unit_frame _ h)
  rw [← map_inv] at h
  exact .inr (positiveParabolicPSL_unit_frame _ h)

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
