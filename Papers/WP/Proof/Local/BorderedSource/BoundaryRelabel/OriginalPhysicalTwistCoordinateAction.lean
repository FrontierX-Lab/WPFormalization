import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousAxialPhysicalTranslation
import Papers.WP.Proof.Spectral.Huang.PantsConjugacy.MarkedConjugacy

/-! Exact single-waist twists descend through the actual open
conjugacy quotient and obey the ordinary real-parameter laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking
open WP.V5.Spectral.PantsConjugacyProof (conjugate_of_marked_class_eq)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private def markedFrameMove (c : PSL2) (rho : BorderedWP.MarkedRepresentation P L) :
    BorderedWP.MarkedRepresentation P L :=
  (original_bordered_postconjugated_representative rho c).choose

private theorem markedFrameMove_eval (c : PSL2) (rho : BorderedWP.MarkedRepresentation P L)
    (d : Deck R.val) :
    (markedFrameMove c rho).val.hom d = c*rho.val.hom d*c⁻¹ :=
  (original_bordered_postconjugated_representative rho c).choose_spec.2 d

private theorem markedRepresentation_eq (rho tau : BorderedWP.MarkedRepresentation P L)
    (h : ∀ d, rho.val.hom d = tau.val.hom d) : rho = tau :=
  Subtype.ext (congrArg FN.Representation.mk (MonoidHom.ext h))

private theorem markedFrameMove_continuous (c : PSL2) :
    Continuous (markedFrameMove (P := P) (L := L) c) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous fun rho : BorderedWP.MarkedRepresentation P L => (markedFrameMove c rho).val.hom d
  simp only [markedFrameMove_eval]
  exact (continuous_const.mul ((continuous_representation_evaluation R d).comp continuous_subtype_val)).mul
    continuous_const

private theorem markedFrameMove_left_inv (c : PSL2) :
    LeftInverse (markedFrameMove (P := P) (L := L) c⁻¹) (markedFrameMove c) := by
  intro rho
  apply markedRepresentation_eq
  intro d
  rw [markedFrameMove_eval,markedFrameMove_eval]
  group

private def markedFrameHomeomorph (c : PSL2) :
    BorderedWP.MarkedRepresentation P L ≃ₜ BorderedWP.MarkedRepresentation P L where
  toFun := markedFrameMove c
  invFun := markedFrameMove c⁻¹
  left_inv := markedFrameMove_left_inv c
  right_inv rho := by simpa only [inv_inv] using markedFrameMove_left_inv c⁻¹ rho
  continuous_toFun := markedFrameMove_continuous c
  continuous_invFun := markedFrameMove_continuous c⁻¹

/-- The literal mixed marked quotient is open, so the raw jointly
continuous physical twist descends with the same real parameter. -/
theorem original_mixed_marked_projection_isOpenQuotientMap :
    IsOpenQuotientMap (BorderedWP.toMarkedClass (P := P) (L := L)) := by
  let q := BorderedWP.toMarkedClass (P := P) (L := L)
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ hq
  intro U hU
  apply hq.isOpen_preimage.mp
  have hSat : q ⁻¹' (q '' U) = ⋃ c : PSL2, (markedFrameHomeomorph c) '' U := by
    ext tau
    constructor
    · rintro ⟨rho,hR,hEq⟩
      obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq rho tau hEq
      refine mem_iUnion.mpr ⟨c⁻¹,rho,hR,?_⟩
      apply markedRepresentation_eq
      intro d
      change (markedFrameMove c⁻¹ rho).val.hom d = tau.val.hom d
      rw [markedFrameMove_eval,hc d,inv_inv]
    · intro h
      obtain ⟨c,rho,hR,rfl⟩ := mem_iUnion.mp h
      exact ⟨rho,hR,(original_bordered_postconjugated_representative rho c).choose_spec.1.symm⟩
  rw [hSat]
  exact isOpen_iUnion fun c => (markedFrameHomeomorph c).isOpenMap U hU

private theorem changeFrame_physicalAxisTranslation (B A : SL(2,ℝ)) (t : ℝ) :
    physicalAxisTranslation (B*A) t =
      (QuotientGroup.mk B : PSL2) * physicalAxisTranslation A t * (QuotientGroup.mk B : PSL2)⁻¹ := by
  let pr : SL(2,ℝ) →* PSL2 := QuotientGroup.mk' _
  change pr ((B*A)*WP.Geometry.HyperbolicModel.Axial.diagonal t*(B*A)⁻¹) =
    pr B*pr (A*WP.Geometry.HyperbolicModel.Axial.diagonal t*A⁻¹)*(pr B)⁻¹
  rw [←map_inv,←map_mul,←map_mul]
  congr 1
  group

/-- The literal physical twist is natural under any simultaneous
postconjugation of the two actual mixed representations. -/
theorem original_physicalTwistRelation_postconjugate {g : ℕ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (rho tau rho' tau' : BorderedWP.MarkedRepresentation P L) (c : PSL2) (t : ℝ)
    (hRho : ∀ d, rho'.val.hom d = c*rho.val.hom d*c⁻¹)
    (hTau : ∀ d, tau'.val.hom d = c*tau.val.hom d*c⁻¹)
    (h : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    BorderedWP.PhysicalTwistRelation D i rho' tau' t := by
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective c
  have hShift (A : SL(2,ℝ)) (s : ℝ) :
      physicalAxisTranslation (B*A) s = c*physicalAxisTranslation A s*c⁻¹ := by
    rw [changeFrame_physicalAxisTranslation,hB]
  have hNorm {A : SL(2,ℝ)} (hA : NormalizesImageAxis rho.val (D.axis i).deck A) :
      NormalizesImageAxis rho'.val (D.axis i).deck (B*A) := by
    unfold NormalizesImageAxis at hA ⊢
    rw [hRho,physicalLength_conjugate,hShift]
    exact ⟨hA.1,congrArg (fun y => c*y*c⁻¹) hA.2⟩
  obtain ⟨A,hA | ⟨S,hS,hA⟩⟩ := h
  · refine ⟨B*A,Or.inl ⟨hA.1,hNorm hA.2.1,fun d => ?_,fun d => ?_⟩⟩
    · rw [hTau,hRho,hA.2.2.1]
    · rw [hTau,hRho,hA.2.2.2,hShift]
      group
  · refine ⟨B*A,Or.inr ⟨S,hS,hNorm hA.1,fun d => ?_,?_⟩⟩
    · rw [hTau,hRho,hA.2.1]
    · rw [hTau,hRho,hA.2.2,hShift]
      group

/-- The output marked class is independent of the representative on
which one evaluates the original physical twist. -/
theorem original_physicalTwistRelation_conjugate_class {g : ℕ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (rho tau rho' tau' : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hR : BorderedWP.toMarkedClass rho = BorderedWP.toMarkedClass rho')
    (h : BorderedWP.PhysicalTwistRelation D i rho tau t)
    (h' : BorderedWP.PhysicalTwistRelation D i rho' tau' t) :
    BorderedWP.toMarkedClass tau = BorderedWP.toMarkedClass tau' := by
  obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq rho rho' hR
  let u := markedFrameMove c⁻¹ tau
  have hU := original_physicalTwistRelation_postconjugate D i rho tau rho' u c⁻¹ t
    (fun d => by rw [hc,inv_inv]) (fun d => markedFrameMove_eval c⁻¹ tau d) h
  have he := original_bordered_physical_twist_unique i rho' u tau' t hU h'
  rw [←he]
  exact (original_bordered_postconjugated_representative tau c⁻¹).choose_spec.1.symm

#print axioms original_mixed_marked_projection_isOpenQuotientMap
#print axioms original_physicalTwistRelation_postconjugate
#print axioms original_physicalTwistRelation_conjugate_class

end WP.V5.BoundaryRelabelProposal
