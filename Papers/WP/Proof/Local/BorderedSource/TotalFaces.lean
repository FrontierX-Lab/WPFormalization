import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! Actual varying-external-length holonomy quotients on a FIXED zero-pattern
face. The topology comes from length/representation products and actual
quotients, never from a disjoint-sum topology on the uncountable parameter. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP

abbrev LengthFace (n : ℕ) (Z : Set (Fin n)) :=
  {L : Fin n→ℝ // ∀ i, (i∈Z → L i=0) ∧ (i∉Z → 0<L i)}

lemma LengthFace.nonnegative {n : ℕ} {Z : Set (Fin n)} (L : LengthFace n Z) :
    ∀ i, 0 ≤ L.val i := by
  classical
  intro i
  by_cases hi : i∈Z
  · rw [(L.property i).1 hi]
  · exact le_of_lt ((L.property i).2 hi)

/-- ALL actual mixed-admissible representations with external lengths on this
face. Their primitive peripheral words and physical lengths stay literal. -/
def TotalRepresentation {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :=
  {p : LengthFace n Z × Representation R // MixedAdmissible P p.1.val p.2}

instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : TopologicalSpace (TotalRepresentation P Z) :=
  inferInstanceAs (TopologicalSpace
    {p : LengthFace n Z × Representation R // MixedAdmissible P p.1.val p.2})

/-- Same-length ACTUAL PSL conjugacy, with no free decoder relation. -/
def TotalConjugate {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {Z : Set (Fin n)} (rho sigma : TotalRepresentation P Z) : Prop :=
  rho.val.1=sigma.val.1 ∧ RepresentationConjugate rho.val.2 sigma.val.2

def TotalMarkedClass {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :=
  Quot (@TotalConjugate R n P Z)

instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : TopologicalSpace (TotalMarkedClass P Z) :=
  inferInstanceAs (TopologicalSpace (Quot (@TotalConjugate R n P Z)))
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : MeasurableSpace (TotalMarkedClass P Z) := borel (TotalMarkedClass P Z)
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : BorelSpace (TotalMarkedClass P Z) := ⟨rfl⟩

/-- Same-length full geometric re-marking relation, including the actual
orientation-compatible individually label-preserving geometric automorphisms. -/
def TotalMarkingOrbit {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {Z : Set (Fin n)} (rho sigma : TotalRepresentation P Z) : Prop :=
  rho.val.1=sigma.val.1 ∧
    ∃ a : MulAut (Deck R.val), GeometricMarkingChange P a ∧
      ∃ c : PSL2, ∀ b : Deck R.val,
        sigma.val.2.hom b=c⁻¹*rho.val.2.hom (a b)*c

def TotalModuli {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :=
  Quot (@TotalMarkingOrbit R n P Z)

instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : TopologicalSpace (TotalModuli P Z) :=
  inferInstanceAs (TopologicalSpace (Quot (@TotalMarkingOrbit R n P Z)))
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : MeasurableSpace (TotalModuli P Z) := borel (TotalModuli P Z)
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (Z : Set (Fin n)) : BorelSpace (TotalModuli P Z) := ⟨rfl⟩

/-- The actual inclusion of a single marked slice into the holonomy family. -/
def markedSlice {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {Z : Set (Fin n)} (L : LengthFace n Z) :
    BorderedWP.MarkedClass P L.val → TotalMarkedClass P Z :=
  Quot.map (fun rho=>⟨(L,rho.val),rho.property⟩) (by intro rho sigma h;exact ⟨rfl,h⟩)

/-- The actual inclusion of a single unmarked slice. It preserves every
external peripheral label, including coincident positive side lengths. -/
def moduliSlice {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {Z : Set (Fin n)} (L : LengthFace n Z) :
    BorderedWP.Moduli P L.val → TotalModuli P Z :=
  Quot.map (fun rho=>⟨(L,rho.val),rho.property⟩) (by intro rho sigma h;exact ⟨rfl,h⟩)

lemma continuous_markedSlice {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {Z : Set (Fin n)} (L : LengthFace n Z) :
    Continuous (markedSlice P L) := by
  apply continuous_quot_map
  exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _

lemma measurable_moduliSlice {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) {Z : Set (Fin n)} (L : LengthFace n Z) :
    Measurable (moduliSlice P L) := by
  apply Continuous.measurable
  apply continuous_quot_map
  exact (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The all-zero stratum contains the literal zero boundary vector. -/
def zeroFace (n : ℕ) : LengthFace n univ :=
  ⟨fun _=>0,by intro i; exact ⟨fun _=>rfl,fun hi=>(hi (mem_univ i)).elim⟩⟩

lemma all_zero_face {n : ℕ} (L : LengthFace n univ) : L.val=fun _=>0 := by
  funext i
  exact (L.property i).1 (mem_univ i)

end WP.V5.Local.BorderedSource
