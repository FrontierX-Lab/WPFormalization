import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ContinuousActualMarkedPants
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualMarkedPantsRigidity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction

/-! External lengths alone give the actual total marked trinion on
any face, with a continuous section of literal oriented representations. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- The chosen actual trinion representations are a continuous section
over the original external-length face. -/
theorem exists_continuous_actual_marked_pants_face_section
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0)
    (Z : Set (Fin 3)) :
    ∃ rho : LengthFace 3 Z → TotalRepresentation P Z,
      Continuous rho ∧ ∀ L, (rho L).val.1 = L := by
  obtain ⟨W,hW⟩ := exists_continuous_actual_marked_pants R P E
  let r (L : LengthFace 3 Z) : {L : Fin 3 → ℝ // ∀ i, 0 ≤ L i} :=
    ⟨L.val,L.nonnegative⟩
  let S (L : LengthFace 3 Z) : TotalRepresentation P Z :=
    ⟨(L,(W (r L)).val),(W (r L)).property⟩
  have hr : Continuous r := continuous_subtype_val.subtype_mk _
  exact ⟨S,(continuous_id.prodMk (hW.comp hr)).subtype_mk _,fun _ => rfl⟩

/-- The exact original total marked pants chart is its external length
map, and its inverse is a continuous projection of the literal section. -/
def actual_marked_pants_length_face_homeomorph
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0)
    (Z : Set (Fin 3)) : TotalMarkedClass P Z ≃ₜ LengthFace 3 Z := by
  classical
  let s := (exists_continuous_actual_marked_pants_face_section R P E Z).choose
  have hs := (exists_continuous_actual_marked_pants_face_section R P E Z).choose_spec
  let q : TotalRepresentation P Z → TotalMarkedClass P Z := Quot.mk _
  have hQ : IsQuotientMap q := isQuotientMap_quot_mk
  refine {
    toFun := totalMarkedLength P Z
    invFun := q ∘ s
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hQ.continuous_iff.mpr (continuous_fst.comp continuous_subtype_val)
    continuous_invFun := continuous_quot_mk.comp hs.1 }
  · intro x
    induction x using Quot.inductionOn with
    | _ rho =>
      let L := rho.val.1
      let r : MarkedRepresentation P L.val := ⟨rho.val.2,rho.property⟩
      let u : MarkedRepresentation P L.val :=
        ⟨(s L).val.2,congrArg Subtype.val (hs.2 L) ▸ (s L).property⟩
      obtain ⟨c,hc⟩ := actual_original_pants_representations_conjugate R P E L.val u r
      change Quot.mk _ (s L) = Quot.mk _ rho
      exact Quot.sound (show TotalConjugate (s L) rho from ⟨hs.2 L,c,hc⟩)
  · intro L
    exact hs.2 L

@[simp] theorem actual_marked_pants_length_face_homeomorph_apply
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0)
    (Z : Set (Fin 3)) (x : TotalMarkedClass P Z) :
    actual_marked_pants_length_face_homeomorph R P E Z x = totalMarkedLength P Z x := rfl

end WP.V5.Local.BorderedWP.TraceCoordinates
