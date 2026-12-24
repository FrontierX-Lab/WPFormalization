import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberJointCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRelativePositiveFNCoordinates
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp

/-! The actual local outer lengths are read from the original fixed
boundary lengths and the positive retained ambient cuff lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.ReindexedCut

variable {g n a k m : ℕ} (i : Fin (pantsDimension g n)) {Z : Set (Fin n)}
  (L : LengthFace n Z) (label : Fin a → Fin n) (cuff : Fin k → {j // j ≠ i})
  (e : Fin (a+k) ≃ Fin m)

local notation "X" => {x : OtherCuffVector i // ∀ j, 0 < x j}
local notation "Z'" => (e.symm ⁻¹' chamberLengthFaceZeros (k := k) Z label)

/-- The whole original chamber length vector, including duplicate retained
physical cuffs, is the pullback of the specified outer boundary face. -/
def original_chamber_outer_lengths_from_spectators (x : X) : LengthFace m Z' := by
  refine ⟨Fin.append (fun j => L.val (label j)) (fun j => x.val (cuff j)) ∘ e.symm,fun j => ?_⟩
  change (e.symm j ∈ chamberLengthFaceZeros (k := k) Z label →
    (Fin.append (fun j => L.val (label j)) (fun j => x.val (cuff j))) (e.symm j) = 0) ∧
    (e.symm j ∉ chamberLengthFaceZeros (k := k) Z label →
      0 < (Fin.append (fun j => L.val (label j)) (fun j => x.val (cuff j))) (e.symm j))
  generalize he : e.symm j = b
  induction b using Fin.addCases with
  | left h =>
    have hZero : Fin.castAdd k h ∈ chamberLengthFaceZeros (k := k) Z label ↔ label h ∈ Z := by
      constructor
      · rintro ⟨d,hd,he⟩
        exact (Fin.castAdd_inj.mp he) ▸ hd
      · exact fun h => ⟨_,h,rfl⟩
    simpa only [Fin.append_left,hZero] using L.property (label h)
  | right h =>
    have hn : Fin.natAdd a h ∉ chamberLengthFaceZeros (k := k) Z label := by
      rintro ⟨d,_,he⟩
      have hv := congrArg Fin.val he
      simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
      omega
    rw [Fin.append_right]
    exact ⟨fun h => (hn h).elim,fun _ => x.property (cuff h)⟩

theorem measurable_original_chamber_outer_lengths_from_spectators :
    Measurable (original_chamber_outer_lengths_from_spectators i L label cuff e) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  change Measurable (fun x : X =>
    Fin.append (fun j => L.val (label j)) (fun j => x.val (cuff j)) (e.symm j))
  induction e.symm j using Fin.addCases with
  | left h => simpa only [Fin.append_left] using (measurable_const : Measurable fun _ : X => L.val (label h))
  | right h =>
    simp only [Fin.append_right]
    exact (measurable_pi_apply (cuff h)).comp measurable_subtype_coe

/-- Literal signed conjugate reference primitives have the same marked
physical length under every original marked homomorphism. -/
theorem markedPhysicalLength_eq_of_signed_conjugate {R : CofiniteSurfaceGroup}
    (rho : Representation R) {a b : Deck R.val} (h : pslConjugateOrInverse a b) :
    physicalLength (rho.hom b) = physicalLength (rho.hom a) := by
  obtain ⟨c,h | h⟩ := h
  · rw [h,map_mul,map_mul,map_inv,physicalLength_conjugate]
  · rw [h,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv]

/-- The retained cuff labels determine exactly the original physical
outer vector of the actual mixed chamber restriction. -/
theorem original_chamber_outer_lengths_read_marked_restriction
    {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup}
    {P : PeripheralSystem R.val n} {P₁ : PeripheralSystem S.val (a+k)}
    {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking S Γ P₁ Q B) (hSub : Deck Γ ≤ Deck R.val)
    (D : ReferencePants R P g) (rho : BorderedWP.MarkedRepresentation P L.val)
    (x : X) (hX : ∀ j, x.val j = physicalLength (rho.val.hom (D.axis j.val).deck))
    (hCuff : ∀ j, pslConjugateOrInverse (D.axis (cuff j).val).deck (Subgroup.inclusion hSub (B.axis j).deck)) :
    (original_chamber_outer_lengths_from_spectators i L label cuff e x).val =
      actualMarkedChamberLengths M hSub rho label ∘ e.symm := by
  funext u
  change Fin.append (fun j => L.val (label j)) (fun j => x.val (cuff j)) (e.symm u) =
    actualMarkedChamberLengths M hSub rho label (e.symm u)
  induction e.symm u using Fin.addCases with
  | left h => simp only [actualMarkedChamberLengths,Fin.append_left]
  | right h =>
    rw [actualMarkedChamberLengths,Fin.append_right,Fin.append_right,hX]
    change physicalLength (rho.val.hom (D.axis (cuff h).val).deck) =
      physicalLength (rho.val.hom (Subgroup.inclusion hSub (M.equivalence (P₁.generator (Fin.natAdd a h)))))
    have he := pslConjugate_inclusion hSub (M.boundary_labels h)
    exact markedPhysicalLength_eq_of_signed_conjugate rho.val (pslConjugate_trans he (pslConjugate_symm (hCuff h)))

#print axioms original_chamber_outer_lengths_from_spectators
#print axioms measurable_original_chamber_outer_lengths_from_spectators
#print axioms markedPhysicalLength_eq_of_signed_conjugate
#print axioms original_chamber_outer_lengths_read_marked_restriction

end WP.V5.BoundaryRelabelProposal
