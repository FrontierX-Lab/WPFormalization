import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFinePantsChamberRigidity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceCuffLengthCentres
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwistCentreContinuity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedFNFromCuffSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedDisjointPhysicalTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualDisjointRetwistLength
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedBorelLengths

/-! The original fixed mixed FN chart is constructed from genuine
geometric data before any WP measure or moduli identification is used. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal WP.V5.Local.BasedCarrier

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

set_option maxHeartbeats 1600000 in
-- Use the actual trace witnesses on the same marked quotient as the cuff lengths.
/-- A genuine originally marked (0,3) system, admissible original physical
waist twists and local exact length sections give the full fixed FN chart. -/
theorem exists_actual_fixed_FN_coordinates_of_raw_twists_and_length_sections
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (R₃ : CofiniteSurfaceGroup) (P₃ : PeripheralSystem R₃.val 3)
    (D₃ : ReferencePants R₃ P₃ 0) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hRet : ∀ i, RetainsMixedSliceUnderPhysicalTwist (L := L) D i)
    (hPhysical : ∀ ell : PositiveInternalCuffLengths g n,
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → BorderedWP.MarkedClass P L, Continuous s ∧
          ∀ z : U, ∀ (ρ : BorderedWP.MarkedRepresentation P L),
            BorderedWP.toMarkedClass ρ = s z →
              ∀ i, physicalLength (ρ.val.hom (D.axis i).deck) = z.val.val i) :
    Nonempty (BorderedWP.ClassicalFNCoordinates D L) := by
  classical
  let I := Fin (pantsDimension g n)
  let X := BorderedWP.MarkedClass P L
  let M := BorderedWP.MarkedRepresentation P L
  let Z : Set (Fin n) := {i | L i = 0}
  let L₀ : LengthFace n Z := ⟨L,fun i => ⟨id,fun h => lt_of_le_of_ne (hL i) (Ne.symm h)⟩⟩
  choose F hF hZero hAdd hMoves hRead using fun i : I =>
    original_bordered_joint_waist_action_of_retained_admissibility D i l (hRet i)
  let action (i : I) (xt : X × ℝ) := F i xt.1 xt.2
  have hMove (ρ : M) (i : I) (t : ℝ) : ∃ τ : M, BorderedWP.PhysicalTwistRelation D i ρ τ t :=
    (hMoves i ρ t).imp fun _ h => h.1
  have hCommute (i j : I) (x : X) (s t : ℝ) (hij : i ≠ j) :
      action i (action j (x,s),t) = action j (action i (x,t),s) :=
    original_marked_disjoint_physical_twists_commute_of_exists D F hMove
      (fun ρ τ i t h => hRead i ρ τ t h) j i hij.symm x s t
  let d (x : X) (i : I) := actual_totalMarkedPhysicalLength P Z (D.axis i) (markedSlice P L₀ x)
  have hd (x : X) (i : I) : 0 < d x i := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    let a : AxialPSL := ⟨ρ.val.hom (D.axis i).deck, marked_reference_axis_is_axial ρ l (D.axis i)⟩
    exact (exists_actualAxialPhysicalTranslation_frame a).choose_spec.1
  let length (x : X) : PositiveInternalCuffLengths g n := ⟨d x,hd x⟩
  have hLength : Continuous length := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_actual_totalMarkedPhysicalLength P Z l (D.axis i)).comp
      (continuous_markedSlice P L₀)
  have hActual (ρ : M) (i : I) :
      (length (BorderedWP.toMarkedClass ρ)).val i =
        physicalLength (ρ.val.hom (D.axis i).deck) := rfl
  have hSection (ell : PositiveInternalCuffLengths g n) :
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → X, Continuous s ∧ ∀ z : U, length (s z) = z.val := by
    obtain ⟨U,hU,hEll,s,hs,hS⟩ := hPhysical ell
    refine ⟨U,hU,hEll,s,hs,fun z => ?_⟩
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (s z)
    have he : BorderedWP.toMarkedClass ρ = s z := hρ
    rw [←he]
    exact Subtype.ext (funext fun i => (hActual ρ i).trans (hS z ρ he i))
  have hInvar (i : I) (x : X) (t : ℝ) : length (action i (x,t)) = length x := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨τ,hτ⟩ := hMove ρ i t
    change length (action i (BorderedWP.toMarkedClass ρ,t)) = length (BorderedWP.toMarkedClass ρ)
    rw [show action i (BorderedWP.toMarkedClass ρ,t) = _ from hRead i ρ τ t hτ]
    exact Subtype.ext (funext fun j =>
      original_physical_twist_preserves_reference_cuff_length D i j ρ τ t hτ)
  have hOrbit (x y : X) (h : length x = length y) :
      ∃ t, original_fixedCuffTwistWord action x t = y := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨σ,rfl⟩ := Quot.exists_rep y
    have hLength' (i : I) : physicalLength (ρ.val.hom (D.axis i).deck) =
        physicalLength (σ.val.hom (D.axis i).deck) := congrArg (fun x => x.val i) h
    exact original_fine_chamber_twist_orbit D l action hRead hMove ρ σ
      (actual_reference_fine_chambers_have_unique_conjugator D l R₃ P₃ D₃ ρ σ hLength')
  obtain ⟨v,hSpectator,hActive,hAx⟩ :=
    original_reference_pants_has_fixed_twist_length_centres_and_axial D
  let test (i : I) (x : X) := actual_totalMarkedWordLength P Z (v i) (markedSlice P L₀ x)
  have hCont (i : I) : Continuous (test i) := by
    apply Continuous.comp _ (continuous_markedSlice P L₀)
    exact continuous_actual_totalMarkedWordLength P Z (v i) fun ρ =>
      hAx i (⟨ρ.val.2,ρ.property⟩ : BorderedWP.MarkedRepresentation P ρ.val.1.val)
  have hEval (i j : I) (ρ τ : M) (t : ℝ) (ht : BorderedWP.PhysicalTwistRelation D j ρ τ t) :
      test i (action j (BorderedWP.toMarkedClass ρ,t)) = physicalLength (τ.val.hom (v i)) := by
    rw [show action j (BorderedWP.toMarkedClass ρ,t) = _ from hRead j ρ τ t ht]
    rfl
  have hPass (i j : I) (x : X) (t : ℝ) (hij : i ≠ j) :
      test i (action j (x,t)) = test i x := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    obtain ⟨τ,hτ⟩ := hMove ρ j t
    exact (hEval i j ρ τ t hτ).trans (hSpectator i j hij ρ τ t hτ)
  have hCentre (i : I) (x : X) : ∃ q : ℝ,
      StrictAntiOn (fun t => test i (action i (x,t))) (Iic q) ∧
      StrictMonoOn (fun t => test i (action i (x,t))) (Ici q) := by
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
    choose τ hτ using hMove ρ i
    let f (t : ℝ) := test i (action i (BorderedWP.toMarkedClass ρ,t))
    change ∃ q, StrictAntiOn f (Iic q) ∧ StrictMonoOn f (Ici q)
    rw [show f = (fun t => physicalLength ((τ t).val.hom (v i))) from
      funext fun t => hEval i i ρ (τ t) t (hτ t)]
    exact hActive i ρ τ hτ
  obtain ⟨q,hq,hCov⟩ := continuous_transverse_twist_centres action test hF hCont hAdd
    hCommute hPass hCentre
  exact exists_actual_fixed_FN_coordinates_of_local_cuff_sections action hF hRead hMove
    length hLength hActual hInvar hSection hOrbit (fun x i => q i x) (continuous_pi hq)
    (fun i x t => funext fun j => hCov j i x t)

end WP.V5.Local.BorderedSource
