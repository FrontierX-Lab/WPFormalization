import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality

/-! Grade-preserving isomorphisms give the actual transitions of
projective schemes over the same base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousIdeal

namespace WP.AlgebraicGeometry

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]

private def gradedForward (e : A ≃+* B) (h : ∀ n x, e x ∈ H n ↔ x ∈ G n) : G →+*ᵍ H where
  toRingHom := e.toRingHom
  map_mem := (h _ _).mpr

private theorem gradedEquiv_irrelevant (e : A ≃+* B) (h : ∀ n x, e x ∈ H n ↔ x ∈ G n) :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map (gradedForward e h) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn y hy
  have hx : e.symm y ∈ G n := (h n _).mp (by rwa [e.apply_symm_apply])
  have hMap := Ideal.mem_map_of_mem (gradedForward e h : A →+* B)
    (HomogeneousIdeal.mem_irrelevant_of_mem G hn hx)
  change e (e.symm y) ∈ _ at hMap
  rwa [e.apply_symm_apply] at hMap

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing G] [GradedRing H] in
private theorem reverseDegree (e : A ≃+* B) (h : ∀ n x, e x ∈ H n ↔ x ∈ G n) :
    ∀ n y, e.symm y ∈ G n ↔ y ∈ H n := fun n y => by
  simpa only [e.apply_symm_apply] using (h n (e.symm y)).symm

private theorem projMap_eq_of_graded_eq {f g : G →+*ᵍ H}
    (hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f)
    (hg : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map g)
    (h : f = g) : Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- The scheme transition is the original Proj functor applied to the graded ring comparison. -/
def projectiveIsoOfDegreeAgreement (e : A ≃+* B) (h : ∀ n x, e x ∈ H n ↔ x ∈ G n) :
    Proj G ≅ Proj H := by
  let f := gradedForward e h
  let g := gradedForward e.symm (reverseDegree e h)
  let hf := gradedEquiv_irrelevant e h
  let hg := gradedEquiv_irrelevant e.symm (reverseDegree e h)
  refine {
    hom := Proj.map g hg
    inv := Proj.map f hf
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · rw [← Proj.map_comp f g hf hg]
    have hId : g.comp f = GradedRingHom.id G := by
      ext x
      exact e.symm_apply_apply x
    exact (projMap_eq_of_graded_eq _ _ hId).trans Proj.map_id
  · rw [← Proj.map_comp g f hg hf]
    have hId : f.comp g = GradedRingHom.id H := by
      ext y
      exact e.apply_symm_apply y
    exact (projMap_eq_of_graded_eq _ _ hId).trans Proj.map_id

/-- The Proj comparison preserves the literal morphism to the common affine coefficient base. -/
theorem projectiveIsoOfDegreeAgreement_over {R : Type} [CommRing R]
    (e : A ≃+* B) (h : ∀ n x, e x ∈ H n ↔ x ∈ G n)
    (a : R →+* G 0) (b : R →+* H 0) (hab : ∀ r, e (a r).val = (b r).val) :
    (projectiveIsoOfDegreeAgreement e h).hom ≫ Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom b) =
      Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom a) := by
  let g := gradedForward e.symm (reverseDegree e h)
  let hg := gradedEquiv_irrelevant e.symm (reverseDegree e h)
  have hCoeff : (mapGradedDegreeZero g).comp b = a := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change e.symm (b r).val = (a r).val
    exact e.symm_apply_eq.mpr (hab r).symm
  change Proj.map g hg ≫ Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom b) = _
  rw [← Category.assoc, proj_map_toSpecZero, Category.assoc, ← Spec.map_comp]
  apply congrArg (Proj.toSpecZero G ≫ ·)
  apply congrArg Spec.map
  exact CommRingCat.hom_ext hCoeff

/-- The actual Proj comparison respects composition of the original
degree-preserving coordinate changes. -/
theorem projectiveIsoOfDegreeAgreement_trans
    {C υ : Type} [CommRing C] [SetLike υ C] [AddSubgroupClass υ C]
    {I : ℕ → υ} [GradedRing I]
    (e : A ≃+* B) (f : B ≃+* C)
    (he : ∀ n x, e x ∈ H n ↔ x ∈ G n)
    (hf : ∀ n x, f x ∈ I n ↔ x ∈ H n) :
    projectiveIsoOfDegreeAgreement (e.trans f) (fun n x => (hf n (e x)).trans (he n x)) =
      projectiveIsoOfDegreeAgreement e he ≪≫ projectiveIsoOfDegreeAgreement f hf := by
  let he' := reverseDegree e he
  let hf' := reverseDegree f hf
  let j := gradedForward e.symm he'
  let k := gradedForward f.symm hf'
  let hj := gradedEquiv_irrelevant e.symm he'
  let hk := gradedEquiv_irrelevant f.symm hf'
  let h := fun n x => (hf n (e x)).trans (he n x)
  let r := gradedForward (e.trans f).symm (reverseDegree (e.trans f) h)
  let hr := gradedEquiv_irrelevant (e.trans f).symm (reverseDegree (e.trans f) h)
  apply Iso.ext
  change Proj.map r hr = Proj.map j hj ≫ Proj.map k hk
  rw [← Proj.map_comp]
  apply projMap_eq_of_graded_eq
  ext x
  rfl

end WP.AlgebraicGeometry
