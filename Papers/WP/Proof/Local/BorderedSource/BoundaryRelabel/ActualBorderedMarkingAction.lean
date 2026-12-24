import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling

/-! The actual reference geometric mapping class group acts by inverse
precomposition on every physical fixed boundary-length holonomy slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BorderedWP

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (L : Fin n → ℝ) (M : GeometricMarkingGroup P)

private def inversePeripheralRelabelling (a : M.geometricAut) :
    PeripheralRelabelling P (Equiv.refl (Fin n)) := by
  have h := geometricMarkingChange_inv P ((M.geometric_mem a.val).mp a.property)
  exact {
    deck := a.val.symm
    peripheral := fun i => let ⟨b,hb⟩ := Classical.indefiniteDescription _ (h.1 i)
      ⟨b,Or.inl hb⟩
    lift := Classical.choose h.2
    lift_isotopy := (Classical.choose_spec h.2).1
    lift_equivariant := (Classical.choose_spec h.2).2 }

private theorem bordered_precompose_admissible (a : M.geometricAut)
    (ρ : MarkedRepresentation P L) : MixedAdmissible P L (precompose P L a ρ) := by
  exact (inversePeripheralRelabelling P M a).precompose_mixedAdmissible P L ρ

private def geometricPrecomposition (a : M.geometricAut) : Function.End (MarkedClass P L) :=
  (inversePeripheralRelabelling P M a).moveMarkedClass P L

private theorem continuous_geometricPrecomposition (a : M.geometricAut) :
    Continuous (geometricPrecomposition P L M a) :=
  (inversePeripheralRelabelling P M a).continuous_moveMarkedClass P L

private def geometricPrecompositionHom : M.geometricAut →* Function.End (MarkedClass P L) where
  toFun := geometricPrecomposition P L M
  map_one' := by
    funext x
    induction x using Quot.ind with
    | _ ρ =>
      apply congrArg toMarkedClass
      apply Subtype.ext
      apply congrArg Representation.mk
      ext d
      rfl
  map_mul' a b := by
    funext x
    induction x using Quot.ind with
    | _ ρ =>
      apply congrArg toMarkedClass
      apply Subtype.ext
      apply congrArg Representation.mk
      ext d
      rfl

private theorem inner_acts_trivially :
    M.inner ≤ (geometricPrecompositionHom P L M).ker := by
  intro a ha
  obtain ⟨b,hb⟩ := (M.inner_mem a).mp ha
  change geometricPrecomposition P L M a = 1
  funext x
  induction x using Quot.ind with
  | _ ρ =>
    apply Quot.sound
    refine ⟨(ρ.val.hom b)⁻¹,fun d => ?_⟩
    change ρ.val.hom d = ((ρ.val.hom b)⁻¹)⁻¹ * ρ.val.hom (a.val.symm d) * (ρ.val.hom b)⁻¹
    rw [hb, MulAut.conj_symm_apply, map_mul, map_mul, map_inv]
    group

private def mappingClassPrecompositionHom : MappingClass P M →* Function.End (MarkedClass P L) := by
  letI := M.inner_normal
  exact QuotientGroup.lift M.inner (geometricPrecompositionHom P L M) (inner_acts_trivially P L M)

private theorem mappingClassOf_surjective : Function.Surjective (mappingClassOf P M) := by
  let : M.inner.Normal := M.inner_normal
  exact QuotientGroup.mk'_surjective M.inner

private theorem markingOrbit_equivalence : Equivalence (@MarkingOrbit R n P L) := by
  constructor
  · intro ρ
    exact ⟨1,geometricMarkingChange_one P,1,fun d => by simp⟩
  · rintro ρ σ ⟨a,ha,h,hEq⟩
    refine ⟨a⁻¹,geometricMarkingChange_inv P ha,h⁻¹,fun d => ?_⟩
    have hd : σ.val.hom (a⁻¹ d) = h⁻¹ * ρ.val.hom d * h := by
      simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using hEq (a⁻¹ d)
    rw [hd]
    group
  · rintro ρ σ τ ⟨a,ha,u,hu⟩ ⟨b,hb,v,hv⟩
    refine ⟨a*b,geometricMarkingChange_mul P ha hb,u*v,fun d => ?_⟩
    rw [hv,hu]
    change v⁻¹ * (u⁻¹ * ρ.val.hom (a (b d)) * u) * v =
      (u*v)⁻¹ * ρ.val.hom (a (b d)) * (u*v)
    group

/-- Equality in actual fixed-length moduli is the full oriented marking
relation on the original physical representations. -/
theorem bordered_toModuli_eq_iff_markingOrbit (ρ σ : MarkedRepresentation P L) :
    toModuli ρ = toModuli σ ↔ MarkingOrbit ρ σ := by
  exact ⟨fun h => (markingOrbit_equivalence P L).eqvGen_iff.mp (Quot.eqvGen_exact h),Quot.sound⟩

/-- The original geometric marking group gives the actual complete orbit
quotient on every fixed boundary-length slice. -/
def actualBorderedInversePrecompositionAction : InversePrecompositionAction P L M where
  admissible := bordered_precompose_admissible P L M
  action := MulAction.ofEndHom (mappingClassPrecompositionHom P L M)
  on_representatives _ _ := rfl
  continuous := by
    intro c
    obtain ⟨a,rfl⟩ := mappingClassOf_surjective P M c
    exact continuous_geometricPrecomposition P L M a
  orbit_fibres := by
    intro x y
    induction x using Quot.ind with
    | _ ρ =>
      induction y using Quot.ind with
      | _ σ =>
        change toModuli ρ = toModuli σ ↔
          ∃ a : MappingClass P M, mappingClassPrecompositionHom P L M a (toMarkedClass ρ) =
            toMarkedClass σ
        constructor
        · intro h
          obtain ⟨a,ha,u,hu⟩ := (bordered_toModuli_eq_iff_markingOrbit P L ρ σ).mp h
          let A : M.geometricAut := ⟨a⁻¹,(M.geometric_mem _).mpr (geometricMarkingChange_inv P ha)⟩
          refine ⟨mappingClassOf P M A,?_⟩
          change toMarkedClass ⟨precompose P L A ρ,bordered_precompose_admissible P L M A ρ⟩ =
            toMarkedClass σ
          exact Quot.sound ⟨u,hu⟩
        · rintro ⟨c,hc⟩
          obtain ⟨a,rfl⟩ := mappingClassOf_surjective P M c
          let τ : MarkedRepresentation P L :=
            ⟨precompose P L a ρ,bordered_precompose_admissible P L M a ρ⟩
          have hOrbit : MarkingOrbit ρ τ := by
            refine ⟨a.val⁻¹,geometricMarkingChange_inv P
              ((M.geometric_mem _).mp a.property),1,fun d => ?_⟩
            change ρ.val.hom (a.val.symm d) = 1⁻¹ * ρ.val.hom (a.val.symm d) * 1
            simp
          exact (Quot.sound hOrbit).trans (congrArg (forgetMarking P L) (show
            toMarkedClass τ = toMarkedClass σ from hc))

end WP.V5.Local.BorderedWP
