import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrbifoldProbability
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeLengthWindow
import Papers.WP.Proof.Local.SupportConjugation.Words
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Primitive geodesic length-window events on the actual measured
fixed-length moduli quotient, including the physical zero-boundary slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres

/-- Two represented deck words classify the same unoriented primitive loop. -/
def PrimitiveLengthConjugateOrInverse {Γ : Type*} [Group Γ] (a b : Γ) : Prop :=
  ∃ c : Γ, b = c * a * c⁻¹ ∨ b = c * a⁻¹ * c⁻¹

private def PrimitiveElement {Γ : Type*} [Group Γ] (a : Γ) : Prop :=
  a ≠ 1 ∧ ∀ b : Γ, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a

private theorem samePrimitiveClass_mulEquiv {Γ Δ : Type*} [Group Γ] [Group Δ]
    (e : Γ ≃* Δ) (a b : Γ) : PrimitiveLengthConjugateOrInverse (e a) (e b) ↔ PrimitiveLengthConjugateOrInverse a b := by
  constructor
  · rintro ⟨c,h | h⟩
    · refine ⟨e.symm c,Or.inl ?_⟩
      simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg e.symm h
    · refine ⟨e.symm c,Or.inr ?_⟩
      simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply] using congrArg e.symm h
  · rintro ⟨c,h | h⟩
    · exact ⟨e c,Or.inl (by simpa only [map_mul,map_inv] using congrArg e h)⟩
    · exact ⟨e c,Or.inr (by simpa only [map_mul,map_inv] using congrArg e h)⟩

private theorem primitiveElement_mulEquiv {Γ Δ : Type*} [Group Γ] [Group Δ]
    (e : Γ ≃* Δ) (a : Γ) : PrimitiveElement (e a) ↔ PrimitiveElement a := by
  constructor
  · intro h
    refine ⟨fun ha => h.1 (by rw [ha,map_one]),?_⟩
    intro b m hm he
    exact h.2 (e b) m hm (by simpa only [map_pow] using congrArg e he)
  · intro h
    refine ⟨fun ha => h.1 (e.injective (ha.trans (map_one e).symm)),?_⟩
    intro b m hm he
    exact h.2 (e.symm b) m hm (by
      simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg e.symm he)

private theorem original_waistLength_conjugate (a c : PSL2) :
    pslWaistLength (c⁻¹ * a * c) = pslWaistLength a := by
  unfold pslWaistLength
  congr 1
  have hMove (x : ℍ) : dist x ((c⁻¹ * a * c) • x) = dist (c • x) (a • (c • x)) := by
    calc
      _ = dist (c • x) (c • ((c⁻¹ * a * c) • x)) :=
        ((isometry_smul ℍ c).dist_eq x ((c⁻¹ * a * c) • x)).symm
      _ = _ := by simp only [mul_smul,smul_inv_smul]
  ext r
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨c • x,(hMove x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨c⁻¹ • x,?_⟩
    simpa only [smul_inv_smul] using hMove (c⁻¹ • x)

private theorem original_axial_lengthWindow_conjugate (a c : PSL2) (I : Set ℝ) :
    (IsAxial (c⁻¹ * a * c) ∧ pslWaistLength (c⁻¹ * a * c) ∈ I) ↔
      IsAxial a ∧ pslWaistLength a ∈ I := by
  rw [original_waistLength_conjugate]
  have h := WP.V5.Local.SupportConjugation.isAxial_conjugate_iff c⁻¹ a
  rw [inv_inv] at h
  exact and_congr h Iff.rfl

/-- A tuple in the physical length windows records distinct original
primitive cyclic classes, with inversion identified. -/
def MarkedPrimitiveLengthTuple {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : MarkedRepresentation P L) (I : Fin k → Set ℝ) : Prop :=
  ∃ a : Fin k → Deck R.val, (∀ i, IsPrimitiveDeck R.val (a i)) ∧
    (∀ i j, i ≠ j → ¬ PrimitiveLengthConjugateOrInverse (a i) (a j)) ∧
    ∀ i, IsAxial (ρ.val.hom (a i)) ∧ pslWaistLength (ρ.val.hom (a i)) ∈ I i

private theorem markedPrimitiveLengthTuple_markingOrbit
    {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {ρ σ : MarkedRepresentation P L} (I : Fin k → Set ℝ) (h : MarkingOrbit ρ σ) :
    MarkedPrimitiveLengthTuple ρ I ↔ MarkedPrimitiveLengthTuple σ I := by
  obtain ⟨e,_,c,h⟩ := h
  constructor
  · rintro ⟨a,hPrim,hPair,hLen⟩
    refine ⟨e.symm ∘ a,?_,?_,?_⟩
    · intro i
      exact (primitiveElement_mulEquiv e.symm (a i)).mpr (hPrim i)
    · intro i j hij he
      exact hPair i j hij ((samePrimitiveClass_mulEquiv e.symm (a i) (a j)).mp he)
    · intro i
      rw [Function.comp_apply,h,MulEquiv.apply_symm_apply]
      exact (original_axial_lengthWindow_conjugate _ c _).mpr (hLen i)
  · rintro ⟨a,hPrim,hPair,hLen⟩
    refine ⟨e ∘ a,?_,?_,?_⟩
    · intro i
      exact (primitiveElement_mulEquiv e (a i)).mpr (hPrim i)
    · intro i j hij he
      exact hPair i j hij ((samePrimitiveClass_mulEquiv e (a i) (a j)).mp he)
    · intro i
      have hh := hLen i
      rw [h] at hh
      exact (original_axial_lengthWindow_conjugate _ c _).mp hh

/-- This event is a predicate on the genuine unmarked WP moduli, with
no choice of marking or representatives. -/
def actualPrimitiveLengthEvent {R : CofiniteSurfaceGroup} {n k : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n → ℝ) (I : Fin k → Set ℝ) : Set (Moduli P L) :=
  Quot.lift (fun ρ : MarkedRepresentation P L => MarkedPrimitiveLengthTuple ρ I)
    (fun _ _ h => propext (markedPrimitiveLengthTuple_markingOrbit I h))

/-- The unmarked event with prescribed open geodesic windows is open on
the actual quotient. Each witnessing tuple is an open actual holonomy test. -/
theorem isOpen_actualPrimitiveLengthEvent {R : CofiniteSurfaceGroup} {n k : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n → ℝ) (I : Fin k → Set ℝ) (hI : ∀ i, IsOpen (I i)) :
    IsOpen (actualPrimitiveLengthEvent P L I) := by
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  let A := {a : Fin k → Deck R.val // (∀ i, IsPrimitiveDeck R.val (a i)) ∧
    ∀ i j, i ≠ j → ¬ PrimitiveLengthConjugateOrInverse (a i) (a j)}
  have hEq : (Quot.mk (fun ρ σ : MarkedRepresentation P L => MarkingOrbit ρ σ)) ⁻¹'
      actualPrimitiveLengthEvent P L I =
      ⋃ a : A, ⋂ i : Fin k, {ρ : MarkedRepresentation P L |
        IsAxial (ρ.val.hom (a.val i)) ∧ pslWaistLength (ρ.val.hom (a.val i)) ∈ I i} := by
    ext ρ
    change MarkedPrimitiveLengthTuple ρ I ↔ _
    constructor
    · rintro ⟨a,hPrim,hPair,hLen⟩
      exact mem_iUnion.mpr ⟨⟨a,hPrim,hPair⟩,mem_iInter.mpr hLen⟩
    · intro h
      obtain ⟨a,ha⟩ := mem_iUnion.mp h
      exact ⟨a.val,a.property.1,a.property.2,mem_iInter.mp ha⟩
  rw [hEq]
  apply isOpen_iUnion
  intro a
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_axial_waist_length_window (I i) (hI i)).preimage
    ((continuous_holonomy_eval (a.val i)).comp continuous_subtype_val)

/-- The representatives indexed by the fixed reference deck are exactly
the primitive signed classes of the original actual represented group. -/
theorem markedPrimitiveLengthTuple_actual_deck_iff
    {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : MarkedRepresentation P L) (I : Fin k → Set ℝ) :
    MarkedPrimitiveLengthTuple ρ I ↔ ∃ a : Fin k → Deck (markedImage ρ),
      (∀ i, IsPrimitiveDeck (markedImage ρ) (a i)) ∧
      (∀ i j, i ≠ j → ¬ PrimitiveLengthConjugateOrInverse (a i) (a j)) ∧
      ∀ i, IsAxial (a i : PSL2) ∧ pslWaistLength (a i : PSL2) ∈ I i := by
  let e : Deck R.val ≃* Deck (markedImage ρ) := MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨fun _ _ h => ρ.property.faithful (congrArg Subtype.val h),ρ.val.hom.rangeRestrict_surjective⟩
  have h (a : Deck R.val) : ((e a : Deck (markedImage ρ)) : PSL2) = ρ.val.hom a := rfl
  constructor
  · rintro ⟨a,hPrim,hPair,hLen⟩
    refine ⟨e ∘ a,fun i => (primitiveElement_mulEquiv e (a i)).mpr (hPrim i),?_,?_⟩
    · intro i j hij he
      exact hPair i j hij ((samePrimitiveClass_mulEquiv e (a i) (a j)).mp he)
    · intro i
      rw [Function.comp_apply,h]
      exact hLen i
  · rintro ⟨a,hPrim,hPair,hLen⟩
    refine ⟨e.symm ∘ a,fun i => (primitiveElement_mulEquiv e.symm (a i)).mpr (hPrim i),?_,?_⟩
    · intro i j hij he
      exact hPair i j hij ((samePrimitiveClass_mulEquiv e.symm (a i) (a j)).mp he)
    · intro i
      rw [Function.comp_apply,← h,e.apply_symm_apply]
      exact hLen i

/-- On the original normalized WP probability the event variable has an
actual probability law, with its mass exactly the orbifold event mass. -/
theorem actual_primitive_length_event_probability
    {R : CofiniteSurfaceGroup} {n g k : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ} {F : ClassicalFNCoordinates D L}
    {M : WPSource.GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν) (hFinite : ν univ ≠ ⊤)
    (I : Fin k → Set ℝ) (hI : ∀ i, IsOpen (I i)) :
    let E := actualPrimitiveLengthEvent P L I
    let f (x : Moduli P L) := @ite Bool (x ∈ E) (Classical.propDecidable _) true false
    let μ := (ν univ)⁻¹ • ν
    Measurable f ∧ IsProbabilityMeasure (μ.map f) ∧ (μ.map f) {true} = (ν univ)⁻¹ * ν E := by
  classical
  intro E f μ
  have hE : MeasurableSet E := (isOpen_actualPrimitiveLengthEvent P L I hI).measurableSet
  have hf : Measurable f := by
    change Measurable (fun x : Moduli P L => if x ∈ E then true else false)
    exact Measurable.ite hE measurable_const measurable_const
  let : IsProbabilityMeasure μ := orbifoldMeasureCharts_normalized_probability O hFinite
  refine ⟨hf,(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_⟩
  have hp : f ⁻¹' ({true} : Set Bool) = E := by
    ext x
    by_cases hx : x ∈ E <;> simp [f,hx]
  rw [Measure.map_apply hf (measurableSet_singleton true),hp]
  exact Measure.smul_apply _ _ _

/-- A nonempty primitive-geodesic event in open length windows has
positive mass for the same actual normalized WP probability. The local
marked mass is divided by its exact finite isotropy. -/
theorem actual_primitive_length_event_probability_pos
    {R : CofiniteSurfaceGroup} {n g k : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ} {F : ClassicalFNCoordinates D L}
    {M : WPSource.GeometricMarkingGroup P} {B : InversePrecompositionAction P L M}
    {ν : Measure (Moduli P L)} (O : OrbifoldMeasureCharts P F M B ν) (hFinite : ν univ ≠ ⊤)
    (I : Fin k → Set ℝ) (hI : ∀ i, IsOpen (I i)) (hE : (actualPrimitiveLengthEvent P L I).Nonempty) :
    0 < ((ν univ)⁻¹ • ν : Measure (Moduli P L)) (actualPrimitiveLengthEvent P L I) := by
  let E := actualPrimitiveLengthEvent P L I
  let q := forgetMarking P L
  have hEO : IsOpen E := isOpen_actualPrimitiveLengthEvent P L I hI
  obtain ⟨x,hx⟩ := hE
  have hxCover : x ∈ ⋃ i, q '' O.domain i := O.cover ▸ mem_univ x
  obtain ⟨i,ρ,hρ,rfl⟩ := mem_iUnion.mp hxCover
  let V := q ⁻¹' E ∩ O.domain i
  have hVO : IsOpen V := (hEO.preimage (continuous_forgetMarking P L)).inter (O.domain_open i)
  have hVP : 0 < markedFNMeasure F V := markedFNMeasure_open_pos hVO ⟨ρ,hx,hρ⟩
  let N := Nat.card (actualStabilizer P L B (O.centre i))
  have hN : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hMass := congrArg (fun α : Measure (Moduli P L) => α E) (O.measure_eq i)
  change (ν.restrict (q '' O.domain i)) E =
    ((N : ℝ≥0∞)⁻¹ • (((markedFNMeasure F).restrict (O.domain i)).map q)) E at hMass
  rw [Measure.restrict_apply hEO.measurableSet,Measure.smul_apply,
    Measure.map_apply (measurable_forgetMarking P L) hEO.measurableSet,
    Measure.restrict_apply ((measurable_forgetMarking P L) hEO.measurableSet),smul_eq_mul] at hMass
  have hPos : 0 < ν (E ∩ (q '' O.domain i)) := by
    rw [hMass]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hN) hVP.ne'
  have hMeasure : 0 < ν E := hPos.trans_le (measure_mono inter_subset_left)
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hFinite) hMeasure.ne'

end WP.V5.Local.BorderedWP
