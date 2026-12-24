import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceOpening

/-! Chart transport and simultaneous marked lifts on an opening. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading


namespace Opening

variable {S : Fixed} (T : Opening S)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n

variable {J : Type} (D : J → S.Decomposition)

open BorderedWP

theorem represent {X : Type} [TopologicalSpace X] (j : J)
    (x : X → T.Param) (hx : Continuous x) (z : X → Z) (hz : Continuous z) :
    ∃ ρ : ∀ y, BorderedWP.MarkedRepresentation S.P (x y).val,
      Continuous (fun y => (ρ y).val) ∧
      ∀ y, BorderedWP.toMarkedClass (ρ y) = (read (T.surface (x y)) D j).symm (z y) := by
  obtain ⟨ρ,hr,hu⟩ := joint_section (D j)
    (fun y => (Fixed.exists_chart (S := T.surface (x y)) (D j)).some) T.cuff
    (continuous_subtype_val.comp hx) z hz
  refine ⟨ρ,hr,fun y => (read (T.surface (x y)) D j).injective ?_⟩
  rw [Homeomorph.apply_symm_apply]
  exact hu y

def transition (j k : J) (z : Z) (a : S.G) (x : T.Param) : Z :=
  read (T.surface x) D k ((show (T.surface x).G from a) • (read (T.surface x) D j).symm z)

theorem continuous_transition (j k : J) (z : Z) (a : S.G) :
    Continuous (T.transition D j k z a) := by
  obtain ⟨ρ,hr,hu⟩ := T.represent D j id continuous_id (fun _ => z) continuous_const
  apply (joint_read_move (D k) ρ
    (fun x => (Fixed.exists_chart (S := T.surface x) (D k)).some) S.M hr a).congr
  intro x
  rw [hu]
  rfl

theorem meeting_of_move {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (M : GeometricMarkingGroup P)
    (ρ τ : BorderedWP.MarkedRepresentation P L) (a : MappingClass P M)
    (h : move P L (actualBorderedInversePrecompositionAction P L M) a
      (BorderedWP.toMarkedClass ρ) = BorderedWP.toMarkedClass τ) :
    ∃ b : M.geometricAut, (mappingClassOf P M b)⁻¹ = a ∧
      ∃ c : PSL2, ∀ w : Deck R.val, ρ.val.hom (b.val w) = c * τ.val.hom w * c⁻¹ := by
  let _ : M.inner.Normal := M.inner_normal
  have hsur : Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨b,rfl⟩ := hsur a
  let B := actualBorderedInversePrecompositionAction P L M
  let σ : BorderedWP.MarkedRepresentation P L := ⟨precompose P L b ρ,B.admissible b ρ⟩
  obtain ⟨c,hc⟩ := WP.V5.Spectral.PantsConjugacyProof.conjugate_of_marked_class_eq σ τ
    ((B.on_representatives b ρ).symm.trans h)
  refine ⟨b⁻¹,by rw [map_inv,inv_inv],c,?_⟩
  intro w
  rw [hc w]
  change ρ.val.hom (b.val.symm w) = c * (c⁻¹ * ρ.val.hom (b.val.symm w) * c) * c⁻¹
  group

end Opening


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
