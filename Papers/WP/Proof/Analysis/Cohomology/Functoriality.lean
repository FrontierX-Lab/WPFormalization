import Papers.WP.Proof.Analysis.Cohomology.EvenCohomology

/-! Algebra maps commuting with the differentials induce algebra maps on the
constructed quotients, with identity and composition laws. -/
noncomputable section
namespace WP.Geometry.Cohomology.ParityDifferential
variable {R A B C : Type*} [CommRing R]
  [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C] [Algebra R C]
variable (D : ParityDifferential R A) (E : ParityDifferential R B)

/-- Restriction of a differential-compatible algebra map to actual cycles. -/
def cycleMap (f : A →ₐ[R] B) (hf : ∀ a, E.d (f a) = f (D.d a)) :
    D.cycles →ₐ[R] E.cycles where
  toFun a := ⟨f a.val, by rw [E.mem_cycles, hf, a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_one' := Subtype.ext (map_one f)
  map_add' a b := Subtype.ext (map_add f a.val b.val)
  map_mul' a b := Subtype.ext (map_mul f a.val b.val)
  commutes' r := Subtype.ext (f.commutes r)

theorem cycleMap_boundary_mem (f : A →ₐ[R] B)
    (hf : ∀ a, E.d (f a) = f (D.d a)) (a : D.cycles) (ha : a ∈ D.boundaries) :
    D.cycleMap E f hf a ∈ E.boundaries := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨f x, by rw [hf, hx]; rfl⟩

/-- The induced map is a genuine algebra map on cohomology. -/
def inducedMap (f : A →ₐ[R] B) (hf : ∀ a, E.d (f a) = f (D.d a)) :
    D.CohomologyRing →ₐ[R] E.CohomologyRing :=
  Ideal.Quotient.liftₐ D.boundaries (E.classMap.comp (D.cycleMap E f hf))
    (fun a ha => (Ideal.Quotient.eq_zero_iff_mem).mpr (D.cycleMap_boundary_mem E f hf a ha))

@[simp] theorem inducedMap_classMap (f : A →ₐ[R] B)
    (hf : ∀ a, E.d (f a) = f (D.d a)) (a : D.cycles) :
    D.inducedMap E f hf (D.classMap a) = E.classMap (D.cycleMap E f hf a) := rfl

theorem inducedMap_id :
    D.inducedMap D (AlgHom.id R A) (fun _ => rfl) = AlgHom.id R D.CohomologyRing := by
  ext x
  obtain ⟨a, rfl⟩ := D.classMap_surjective x
  rfl

theorem inducedMap_comp (F : ParityDifferential R C)
    (f : A →ₐ[R] B) (hf : ∀ a, E.d (f a) = f (D.d a))
    (g : B →ₐ[R] C) (hg : ∀ b, F.d (g b) = g (E.d b)) :
    D.inducedMap F (g.comp f) (fun a => by simp only [AlgHom.comp_apply, hg, hf]) =
      (E.inducedMap F g hg).comp (D.inducedMap E f hf) := by
  ext x
  obtain ⟨a, rfl⟩ := D.classMap_surjective x
  rfl

end WP.Geometry.Cohomology.ParityDifferential
