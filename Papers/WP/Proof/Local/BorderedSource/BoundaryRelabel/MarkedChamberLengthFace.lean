import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberMixedSlice
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel

/-! Restrict the literal mixed representations jointly as the true
retained cuff lengths vary on a fixed original face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CoreCover
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial.Classification

private theorem continuous_axial_physicalLength {X : Type} [TopologicalSpace X]
    (F : X → PSL2) (hF : Continuous F) (hA : ∀ x, IsAxial (F x)) :
    Continuous (fun x => physicalLength (F x)) := by
  have ht (x : X) : 2 < originalAbsoluteTrace (F x) := by
    obtain ⟨A,h⟩ := QuotientGroup.mk_surjective (F x)
    rw [← h,originalAbsoluteTrace_project]
    exact (isAxial_mk_iff A).mp (h.symm ▸ hA x)
  have he (x : X) : physicalLength (F x) = 2 * Real.arcosh (originalAbsoluteTrace (F x) / 2) := by
    obtain ⟨A,h⟩ := QuotientGroup.mk_surjective (F x)
    rw [← h,originalAbsoluteTrace_project]
    have hAxis := (isAxial_mk_iff A).mp (h.symm ▸ hA x)
    exact translationLength_eq_arcosh _ hAxis
  rw [funext he]
  exact continuous_const.mul (Real.continuousOn_arcosh.comp_continuous
    ((continuous_originalAbsoluteTrace.comp hF).div_const 2)
    (fun x => show 1 ≤ originalAbsoluteTrace (F x) / 2 from by linarith [ht x]))

/-- A local zero label is exactly a true original ambient zero label.
Every retained physical cut label stays positive. -/
def chamberLengthFaceZeros {a k n : ℕ} (Z : Set (Fin n)) (label : Fin a → Fin n) :
    Set (Fin (a+k)) :=
  Fin.castAdd k '' (label ⁻¹' Z)

variable {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
  {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  (M : CoreMarking S Γ P Q B) (hSub : Deck Γ ≤ Deck R.val)
  (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
  {P₀ : PeripheralSystem R.val n} {Z : Set (Fin n)}
  (label : Fin a → Fin n)
  (hLabel : ∀ i, pslConjugateOrInverse (P₀.generator (label i))
    (markedChamberDeckEmbedding (R := R) M hSub (P.generator (Fin.castAdd k i))))

private def totalAmbientMarked (rho : TotalRepresentation P₀ Z) :
    BorderedWP.MarkedRepresentation P₀ rho.val.1.val :=
  ⟨rho.val.2,rho.property⟩

include hNonempty in
private theorem actualChamber_cut_length_pos (rho : TotalRepresentation P₀ Z) (i : Fin k) :
    0 < actualMarkedChamberLengths M hSub (totalAmbientMarked rho) label (Fin.natAdd a i) := by
  obtain ⟨f,hf,t,ht,hMove⟩ :=
    (actual_markedChamber_restriction_boundary M hSub hNonempty (totalAmbientMarked rho) i).1
  rw [actualMarkedChamberLengths,Fin.append_right]
  have he : t = physicalLength ((restrictMarkedHolonomy (markedChamberDeckEmbedding
      (R := R) M hSub) rho.val.2).hom (P.generator (Fin.natAdd a i))) :=
    psl_period_eq_translationLength _ f hf t ht hMove
  exact he ▸ ht

private def actualChamberLengthFace (rho : TotalRepresentation P₀ Z) :
    LengthFace (a+k) (chamberLengthFaceZeros (k := k) Z label) := by
  refine ⟨actualMarkedChamberLengths M hSub (totalAmbientMarked rho) label,fun i => ?_⟩
  induction i using Fin.addCases with
  | left j =>
    have hh : Fin.castAdd k j ∈ chamberLengthFaceZeros (k := k) Z label ↔ label j ∈ Z := by
      constructor
      · rintro ⟨u,hu,he⟩
        exact (Fin.castAdd_inj.mp he) ▸ hu
      · exact fun h => ⟨j,h,rfl⟩
    rw [actualMarkedChamberLengths,Fin.append_left,hh]
    exact rho.val.1.property (label j)
  | right j =>
    have hn : Fin.natAdd a j ∉ chamberLengthFaceZeros (k := k) Z label := by
      rintro ⟨u,_,he⟩
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    exact ⟨fun h => (hn h).elim,fun _ => actualChamber_cut_length_pos M hSub hNonempty label rho j⟩

private def restrictChamberTotalRepresentation (rho : TotalRepresentation P₀ Z) :
    TotalRepresentation P (chamberLengthFaceZeros (k := k) Z label) :=
  ⟨(actualChamberLengthFace M hSub hNonempty label rho,
    restrictMarkedHolonomy (markedChamberDeckEmbedding (R := R) M hSub) rho.val.2),
      actual_markedChamber_restriction_mixedAdmissible M hSub (totalAmbientMarked rho) label
        hLabel hNonempty⟩

private theorem continuous_restrictChamberTotalRepresentation :
    Continuous (restrictChamberTotalRepresentation M hSub hNonempty label hLabel (Z := Z)) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    induction i using Fin.addCases with
    | left j =>
      change Continuous fun rho : TotalRepresentation P₀ Z =>
        actualMarkedChamberLengths M hSub (totalAmbientMarked rho) label (Fin.castAdd k j)
      simp only [actualMarkedChamberLengths,Fin.append_left]
      exact (continuous_apply (label j)).comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    | right j =>
      change Continuous fun rho : TotalRepresentation P₀ Z =>
        actualMarkedChamberLengths M hSub (totalAmbientMarked rho) label (Fin.natAdd a j)
      simp only [actualMarkedChamberLengths,Fin.append_right]
      apply continuous_axial_physicalLength
      · let J := markedChamberDeckEmbedding (R := R) M hSub
        have hJ : Continuous fun rho : TotalRepresentation P₀ Z =>
            restrictMarkedHolonomy J rho.val.2 :=
          (continuous_restrictMarkedHolonomy J).comp (continuous_snd.comp continuous_subtype_val)
        exact (continuous_representation_evaluation S (P.generator (Fin.natAdd a j))).comp hJ
      · exact fun rho => (actual_markedChamber_restriction_boundary M hSub hNonempty
          (totalAmbientMarked rho) j).1
  · exact (continuous_restrictMarkedHolonomy _).comp (continuous_snd.comp continuous_subtype_val)

private theorem chamberTotal_restriction_preserves_relation {rho tau : TotalRepresentation P₀ Z}
    (h : TotalConjugate rho tau) : TotalConjugate
      (restrictChamberTotalRepresentation M hSub hNonempty label hLabel rho)
      (restrictChamberTotalRepresentation M hSub hNonempty label hLabel tau) := by
  obtain ⟨hL,hR⟩ := h
  constructor
  · apply Subtype.ext
    funext i
    induction i using Fin.addCases with
    | left j =>
      change actualMarkedChamberLengths M hSub (totalAmbientMarked rho) label (Fin.castAdd k j) =
        actualMarkedChamberLengths M hSub (totalAmbientMarked tau) label (Fin.castAdd k j)
      simp only [actualMarkedChamberLengths,Fin.append_left]
      exact congrArg (fun A : LengthFace n Z => A.val (label j)) hL
    | right j =>
      change actualMarkedChamberLengths M hSub (totalAmbientMarked rho) label (Fin.natAdd a j) =
        actualMarkedChamberLengths M hSub (totalAmbientMarked tau) label (Fin.natAdd a j)
      simp only [actualMarkedChamberLengths,Fin.append_right]
      obtain ⟨p,hp⟩ := hR
      let d := markedChamberDeckEmbedding (R := R) M hSub (P.generator (Fin.natAdd a j))
      change physicalLength (rho.val.2.hom d) = physicalLength (tau.val.2.hom d)
      rw [hp d]
      simpa only [inv_inv] using (physicalLength_conjugate (rho.val.2.hom d) p⁻¹).symm
  · let J := markedChamberDeckEmbedding (R := R) M hSub
    change RepresentationConjugate (restrictMarkedHolonomy J rho.val.2)
      (restrictMarkedHolonomy J tau.val.2)
    exact restrictMarkedHolonomy_conjugate J hR

/-- Restrict the actual original total marked quotient, continuously
and with no change of the physical retained lengths. -/
def restrictChamberTotalMarkedClass :
    TotalMarkedClass P₀ Z → TotalMarkedClass P (chamberLengthFaceZeros (k := k) Z label) :=
  Quot.map (restrictChamberTotalRepresentation M hSub hNonempty label hLabel)
    (fun _ _ h => chamberTotal_restriction_preserves_relation M hSub hNonempty label hLabel h)

theorem continuous_restrictChamberTotalMarkedClass :
    Continuous (restrictChamberTotalMarkedClass M hSub hNonempty label hLabel (Z := Z)) := by
  apply continuous_quot_map
  exact continuous_restrictChamberTotalRepresentation M hSub hNonempty label hLabel

#print axioms continuous_axial_physicalLength
#print axioms continuous_restrictChamberTotalMarkedClass

end WP.V5.BoundaryRelabelProposal
