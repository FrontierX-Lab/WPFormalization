import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedReferencePhysicalTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOriginalMixedWaistTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedWaistAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwist

/-! Physical twists on the actual original marked mixed space retain
admissibility, without either a WP source or a choice of moduli chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.ActualCutFibre WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.Axial WP.V5.Local.CutTree

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ}

/-- The original dividing and HNN raw twists are realized in the same
mixed marked slice, with their exact signed physical time. -/
theorem actual_reference_mixed_waist_has_exact_physical_twists
    (rho : BorderedWP.MarkedRepresentation P L) (a : PSLAxis R.val) (D : CutSides a)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (Q : SL(2, ℝ)) (hQ : NormalizesImageAxis rho.val a.deck Q) (t : ℝ) :
    (IsSeparatingCut D → ∃ tau : BorderedWP.MarkedRepresentation P L,
      SeparatingTwistRelation D rho.val tau.val Q t) ∧
    ∀ S₁ : NonseparatingSides D, ∃ tau : BorderedWP.MarkedRepresentation P L,
      NonseparatingTwistRelation S₁ rho.val tau.val Q t := by
  obtain ⟨Γ,l,hDisc,hFree,m,n₀,cut,p,hf,β,hSimple,c,u,v,f,hGroup,hne,hU,hV,
    hBase,hLeft,hRight,hSeparate,hStable,hWord⟩ :=
      actual_original_mixed_waist_has_cofinite_refinement P rho a D ha
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  have hFrame : range p.axis = range (conjugateAxis Q) := by
    rw [← axisSet_eq_range _ _ p.isometry _ p.period_pos p.translates,hWord,hQ.2]
    apply axisSet_eq_range _ _ (isometry_conjugateAxis Q) _ hQ.1
    intro x
    change (Q * WP.Geometry.HyperbolicModel.Axial.diagonal _ * Q⁻¹) • (Q • axis x) =
      Q • axis (x + _)
    simp only [mul_smul,inv_smul_smul,diagonal_axis]
  exact actual_refined_reference_waist_has_physical_twists Γ l cut p hf β rho D
    hSimple c hGroup u v hne hU hV f hBase hLeft hRight hSeparate hStable Q hQ hFrame t

/-- Faithfulness, marking, the prescribed ends and convex-core geometry
are preserved by every literal original raw physical waist twist. -/
theorem actual_reference_mixed_slice_retains_raw_physical_twist
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n)) :
    RetainsMixedSliceUnderPhysicalTwist (L := L) D i := by
  intro rho sigma t h
  obtain ⟨Q,⟨hSep,hTw⟩ | ⟨S₁,hS₁,hTw⟩⟩ := h
  · obtain ⟨tau,hTau⟩ :=
      (actual_reference_mixed_waist_has_exact_physical_twists rho (D.axis i)
        (D.sides i) (D.simple i) Q hTw.1 t).1 hSep.1
    have hEq := separating_hom_eq_of_same_side_values (D.sides i) hSep sigma.hom tau.val.hom
      (fun v => (hTw.2.1 v).trans (hTau.2.1 v).symm)
      (fun v => (hTw.2.2 v).trans (hTau.2.2 v).symm)
    have he : sigma = tau.val := congrArg FN.Representation.mk hEq
    exact he.symm ▸ tau.property
  · obtain ⟨tau,hTau⟩ :=
      (actual_reference_mixed_waist_has_exact_physical_twists rho (D.axis i)
        (D.sides i) (D.simple i) Q hTw.1 t).2 S₁
    have hEq := nonseparating_hom_eq_of_same_component_values S₁ hS₁ sigma.hom tau.val.hom
      (hTw.2.2.trans hTau.2.2.symm)
      (fun v => (hTw.2.1 v).trans (hTau.2.1 v).symm)
    have he : sigma = tau.val := congrArg FN.Representation.mk hEq
    exact he.symm ▸ tau.property

end WP.V5.BoundaryRelabelProposal
