import Papers.WP.Proof.Analysis.Cohomology.ParityDifferential

/-! The parity-fixed closed part and its quotient. Commutativity of this part is
an explicit algebraic hypothesis, satisfied by even elements of a graded
commutative algebra. No manifold differential algebra is asserted here. -/
noncomputable section
namespace WP.Geometry.Cohomology.ParityDifferential
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (D : ParityDifferential R A)

/-- Closed elements fixed by the parity automorphism. -/
def evenCycles : Subalgebra R A where
  carrier := {a | D.d a = 0 ∧ D.parity a = a}
  zero_mem' := ⟨map_zero _, map_zero _⟩
  one_mem' := ⟨D.d_one, map_one _⟩
  add_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨by rw [map_add, ha, hb, add_zero], by rw [map_add, ea, eb]⟩
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨by rw [D.leibniz, ha, hb, zero_mul, mul_zero, add_zero],
      by rw [map_mul, ea, eb]⟩
  algebraMap_mem' r := ⟨D.d_algebraMap r, D.parity.commutes r⟩

/-- The usual even commutation law; separate from the differential algebra data. -/
class EvenCommutes : Prop where
  comm : ∀ a b : A, D.parity a = a → D.parity b = b → a * b = b * a

instance evenCyclesCommRing [D.EvenCommutes] : CommRing D.evenCycles :=
  { (inferInstance : Ring D.evenCycles) with
    mul_comm := fun a b => Subtype.ext (EvenCommutes.comm a.val b.val a.property.2 b.property.2) }

/-- Forget parity, retaining the same closed element. -/
def evenInclusion : D.evenCycles →ₐ[R] D.cycles where
  toFun a := ⟨a.val, a.property.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Exact elements inside the parity-fixed closed part. -/
def evenBoundaries : Ideal D.evenCycles := D.boundaries.comap D.evenInclusion.toRingHom

instance evenBoundaries_twoSided : D.evenBoundaries.IsTwoSided :=
  inferInstanceAs (D.boundaries.comap D.evenInclusion.toRingHom).IsTwoSided

@[simp] theorem mem_evenBoundaries (a : D.evenCycles) :
    a ∈ D.evenBoundaries ↔ ∃ x : A, D.d x = a.val := Iff.rfl

/-- Even cohomology as the actual quotient, a commutative `R`-algebra when even
elements commute. -/
abbrev EvenRing := D.evenCycles ⧸ D.evenBoundaries

def evenClassMap : D.evenCycles →ₐ[R] D.EvenRing :=
  Ideal.Quotient.mkₐ R D.evenBoundaries

theorem evenClassMap_eq_iff (a b : D.evenCycles) :
    D.evenClassMap a = D.evenClassMap b ↔ ∃ x : A, D.d x = a.val - b.val :=
  Ideal.Quotient.eq

theorem evenClassMap_mul (a b : D.evenCycles) :
    D.evenClassMap (a * b) = D.evenClassMap a * D.evenClassMap b :=
  map_mul D.evenClassMap a b

/-- Inclusion of even classes into total cohomology, induced by representatives. -/
def evenToTotal : D.EvenRing →ₐ[R] D.CohomologyRing :=
  Ideal.Quotient.liftₐ D.evenBoundaries (D.classMap.comp D.evenInclusion)
    (fun _ h => (Ideal.Quotient.eq_zero_iff_mem).mpr h)

@[simp] theorem evenToTotal_mk (a : D.evenCycles) :
    D.evenToTotal (D.evenClassMap a) = D.classMap (D.evenInclusion a) := rfl

theorem evenToTotal_injective : Function.Injective D.evenToTotal := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective R D.evenBoundaries x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective R D.evenBoundaries y
  exact (D.evenClassMap_eq_iff a b).mpr
    ((D.classMap_eq_iff (D.evenInclusion a) (D.evenInclusion b)).mp h)

end WP.Geometry.Cohomology.ParityDifferential
