import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthCountFiniteness
import Mathlib.MeasureTheory.Measure.Count

/-! The physical primitive geodesic length measure counts each signed
conjugacy class once on the genuine unmarked fixed-length moduli space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENat ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel PrimitiveAxisBridge

private theorem natCast_le_enatCard_iff (α : Type*) (k : ℕ) :
    (k : ℕ∞) ≤ ENat.card α ↔ Nonempty (Fin k ↪ α) := by
  classical
  constructor
  · intro hk
    rcases finite_or_infinite α with hFinite | hInfinite
    · let : Fintype α := Fintype.ofFinite α
      rw [ENat.card_eq_coe_fintype_card, ENat.natCast_le_natCast] at hk
      exact ⟨(Fin.castLEEmb hk).trans (Fintype.equivFin α).symm.toEmbedding⟩
    · obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq α k
      exact ⟨(Fintype.equivFinOfCardEq (α := s) (by simpa using hs)).symm.toEmbedding.trans
        (Function.Embedding.subtype _)⟩
  · rintro ⟨e⟩
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
      ENat.card_le_card_of_injective e.injective

private theorem primitiveLengthRel_native_iff (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [IsCancelSMul l.group ℍ] (a b : PrimitiveAxis (DeckGroup l.group) univ) :
    PrimitiveLengthConjugateOrInverse (axisToPSL Γ l a).deck (axisToPSL Γ l b).deck ↔
      Classes.classOf l.group a = Classes.classOf l.group b := by
  rw [Classes.class_eq_iff]
  let e := axisDeckEquiv Γ l
  change PrimitiveLengthConjugateOrInverse (e a.deck) (e b.deck) ↔ _
  constructor
  · rintro ⟨d, h | h⟩
    · exact ⟨e.symm d, Or.inl (by
        simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg e.symm h)⟩
    · exact ⟨e.symm d, Or.inr (by
        simpa only [map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg e.symm h)⟩
  · rintro ⟨d, h | h⟩
    · exact ⟨e d, Or.inl (by simpa only [map_mul, map_inv] using congrArg e h)⟩
    · exact ⟨e d, Or.inr (by simpa only [map_mul, map_inv] using congrArg e h)⟩

private theorem nativeWindow_iff_markedPrimitiveLengthTuple
    {R : CofiniteSurfaceGroup} {n k : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : MarkedRepresentation P L) (I : Set ℝ) (l : SL2Lift (Deck (markedImage ρ)))
    [IsCancelSMul l.group ℍ] :
    MarkedPrimitiveLengthTuple ρ (fun _ : Fin k => I) ↔
      Nonempty (Fin k ↪ {c : Classes.Primitive l.group // Classes.length l.group c ∈ I}) := by
  let Γ := markedImage ρ
  rw [markedPrimitiveLengthTuple_actual_deck_iff]
  constructor
  · rintro ⟨a, hp, hDistinct, hLength⟩
    have hAxis (i : Fin k) := (hLength i).1
    choose f hf p hPos ht using hAxis
    let u (i : Fin k) : PSLAxis Γ := ⟨a i, f i, hf i, p i, hPos i, ht i, (hp i).2⟩
    let v (i : Fin k) := axisToNative Γ l (u i)
    let c (i : Fin k) := Classes.classOf l.group (v i)
    let j (i : Fin k) : {c : Classes.Primitive l.group // Classes.length l.group c ∈ I} :=
      ⟨c i, by
        rw [show Classes.length l.group (c i) = p i from Classes.period_class l.group (v i),
          ← pslWaistLength_eq_period _ _ (hf i) _ (hPos i) (ht i)]
        exact (hLength i).2⟩
    refine ⟨⟨j, fun i h he => ?_⟩⟩
    by_contra hne
    apply hDistinct i h hne
    have hClass : c i = c h := congrArg Subtype.val he
    have heq (q : Fin k) : (axisToPSL Γ l (v q)).deck = a q :=
      (axisDeckEquiv Γ l).apply_symm_apply (a q)
    rw [← heq i, ← heq h]
    exact (primitiveLengthRel_native_iff Γ l (v i) (v h)).mpr hClass
  · rintro ⟨e⟩
    let v (i : Fin k) := Classes.representative l.group (e i).val
    let u (i : Fin k) := axisToPSL Γ l (v i)
    refine ⟨fun i => (u i).deck, ?_, ?_, ?_⟩
    · intro i
      refine ⟨?_, (u i).primitive⟩
      intro he
      change (u i).deck = 1 at he
      have ht := (u i).translates 0
      rw [he] at ht
      have hp := (u i).isometry.injective (by simpa using ht)
      exact (u i).period_pos.ne' hp.symm
    · intro i j hij he
      apply hij
      apply e.injective
      apply Subtype.ext
      have hClass := (primitiveLengthRel_native_iff Γ l (v i) (v j)).mp he
      change Classes.classOf l.group (Classes.representative l.group (e i).val) =
        Classes.classOf l.group (Classes.representative l.group (e j).val) at hClass
      simpa only [Classes.class_representative] using hClass
    · intro i
      let a := u i
      refine ⟨⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩, ?_⟩
      rw [pslWaistLength_eq_period _ _ a.isometry _ a.period_pos a.translates]
      exact (e i).property

/-- The counting measure of literal native primitive classes and their
physical periods in a coherent lift of the given original deck group. -/
def actualPrimitiveDeckLengthMeasure (Γ : SurfaceGroup) : Measure ℝ := by
  let l := surfaceLift Γ
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let : MeasurableSpace (Classes.Primitive l.group) := ⊤
  exact Measure.count.map (Classes.length l.group)

private theorem actualPrimitiveDeckLengthMeasure_eq_count
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : MarkedRepresentation P L) (I : Set ℝ) (hI : MeasurableSet I) :
    actualPrimitiveDeckLengthMeasure (markedImage ρ) I =
      (actualPrimitiveLengthCount P L I (toModuli ρ) : ℝ≥0∞) := by
  let Γ := markedImage ρ
  let l := surfaceLift Γ
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let : MeasurableSpace (Classes.Primitive l.group) := ⊤
  have hl : Measurable (Classes.length l.group) := fun _ _ => trivial
  change (Measure.count.map (Classes.length l.group)) I = _
  rw [Measure.map_apply hl hI, Measure.count_apply (hl hI)]
  let A := {c : Classes.Primitive l.group // Classes.length l.group c ∈ I}
  change (ENat.card A : ℝ≥0∞) = _
  have hThreshold (k : ℕ) : (k : ℕ∞) ≤ ENat.card A ↔
      (k : ℕ∞) ≤ actualPrimitiveLengthCount P L I (toModuli ρ) := by
    rw [natCast_le_enatCard_iff, natCast_le_actualPrimitiveLengthCount_iff]
    exact (nativeWindow_iff_markedPrimitiveLengthTuple ρ I l).symm
  have hCard : ENat.card A = actualPrimitiveLengthCount P L I (toModuli ρ) :=
    le_antisymm
      (ENat.forall_natCast_le_iff_le.mp fun k => (hThreshold k).mp)
      (ENat.forall_natCast_le_iff_le.mp fun k => (hThreshold k).mpr)
  rw [hCard]

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)

/-- The physical length point measure descends to the actual unmarked
moduli by equality on all Borel windows. -/
def actualPrimitiveLengthMeasure : Moduli P L → Measure ℝ :=
  Quot.lift (fun ρ => actualPrimitiveDeckLengthMeasure (markedImage ρ)) (by
    intro ρ σ h
    apply Measure.ext
    intro I hI
    rw [actualPrimitiveDeckLengthMeasure_eq_count ρ I hI,
      actualPrimitiveDeckLengthMeasure_eq_count σ I hI]
    exact congrArg (fun x => (actualPrimitiveLengthCount P L I x : ℝ≥0∞)) (Quot.sound h))

theorem actualPrimitiveLengthMeasure_apply (x : Moduli P L) (I : Set ℝ) (hI : MeasurableSet I) :
    actualPrimitiveLengthMeasure P L x I = (actualPrimitiveLengthCount P L I x : ℝ≥0∞) := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  exact actualPrimitiveDeckLengthMeasure_eq_count ρ I hI

theorem actualPrimitiveLengthMeasure_lt_top (x : Moduli P L) (I : Set ℝ)
    (hI : MeasurableSet I) (hBound : BddAbove I) : actualPrimitiveLengthMeasure P L x I < ⊤ := by
  rw [actualPrimitiveLengthMeasure_apply P L x I hI,
    ← cast_actualPrimitiveLengthCount_toNat P L I hBound x]
  exact ENNReal.natCast_lt_top _

end WP.V5.Local.BorderedWP
