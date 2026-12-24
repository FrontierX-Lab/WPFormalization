import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineGenericEtale

/-! Generic étaleness by restriction to a characteristic-zero affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {X Y : Scheme.{0}}

set_option maxHeartbeats 900000 in
-- Compare the affine pullback of the given finite map with its actual spectrum.
/-- A finite flat map of finite presentation from a reduced scheme is étale
over a nonempty open in the presence of a characteristic-zero domain chart. -/
theorem generic_etale (f : X ⟶ Y) [Flat f] [IsFinite f] [LocallyOfFinitePresentation f]
    [IsReduced X] (j : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion j] :
    ∃ U : Y.Opens, (U : Set Y).Nonempty ∧ ∀ V ≤ U, Etale (f ∣_ V) := by
  let T := pullback f j
  let g := pullback.snd f j
  let a := pullback.fst f j
  let : IsAffine T := isAffine_of_isAffineHom g
  let : IsReduced T := isReduced_of_isOpenImmersion a
  let A := Γ(T, ⊤)
  let m := Spec.preimage (T.isoSpec.inv ≫ g)
  let : Algebra R A := m.hom.toAlgebra
  have he : Spec.algebraMap R A = T.isoSpec.inv ≫ g := Spec.map_preimage _
  let : Module.Finite R A := by
    apply RingHom.finite_algebraMap.mp
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap R A))).mp
    change IsFinite (Spec.algebraMap R A)
    rw [he]
    infer_instance
  let i := T.isoSpec.inv ≫ a
  have hi : i ≫ f = Spec.algebraMap R A ≫ j := by
    unfold i a
    rw [he, Category.assoc, Category.assoc, pullback.condition]
  apply affine_generic_etale f j i hi
  rintro x ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
  obtain ⟨w, rfl⟩ := T.isoSpec.inv.surjective z
  exact ⟨w,hz⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
