import Papers.WP.Proof.Geometry.HyperbolicAxisClassification

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

open WP.External.HyperbolicPacking
open Axial Axial.Classification Axial.Uniqueness Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

/-- Every raw PrimitiveAxis in the actual deck image already has a hyperbolic
SL representative; this is proved from its geometric fields. -/
theorem representedAxis_hyperbolic (u : PrimitiveAxis (DeckGroup Γ) univ)
    (γ : Γ) (hdeck : u.deck = deckEquiv Γ γ) :
    2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
  apply hyperbolic_of_positive_axis γ u.axis u.isometry u.period u.period_pos
  intro t
  have h := u.translates t
  rw [hdeck, deckEquiv_apply] at h
  exact h

/-- Original projected-trace compatibility, with no additional hyperbolicity
assumption on either raw PrimitiveAxis. -/
theorem primitiveAxis_projected_trace_compatible_unconditional
    (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hrel : conjugateOrInverse u.deck v.deck) :
    OrbitSurface.projection Γ '' range u.axis =
      OrbitSurface.projection Γ '' range v.axis := by
  apply primitiveAxis_projected_trace_compatible Γ u v
    (representedAxis_hyperbolic Γ u ((deckEquiv Γ).symm u.deck)
      ((deckEquiv Γ).apply_symm_apply u.deck).symm) hrel

/-- The period of every raw axis is the original trace-length formula. -/
theorem representedAxis_period_eq_traceLength
    (u : PrimitiveAxis (DeckGroup Γ) univ) :
    u.period = traceLength (((deckEquiv Γ).symm u.deck : Γ) : SL(2, ℝ)) := by
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  rw [representedAxis_period_eq Γ u γ hdeck,
    translationLength_eq_traceLength γ (representedAxis_hyperbolic Γ u γ hdeck)]

namespace Classes

omit [IsCancelSMul Γ ℍ] in
theorem relation_refl (u : PrimitiveAxis (DeckGroup Γ) univ) :
    conjugateOrInverse u.deck u.deck := ⟨1, Or.inl (by simp)⟩

omit [IsCancelSMul Γ ℍ] in
theorem relation_symm {u v : PrimitiveAxis (DeckGroup Γ) univ}
    (h : conjugateOrInverse u.deck v.deck) : conjugateOrInverse v.deck u.deck := by
  obtain ⟨b, h | h⟩ := h
  · refine ⟨b⁻¹, Or.inl ?_⟩
    rw [h]
    group
  · refine ⟨b⁻¹, Or.inr ?_⟩
    rw [h]
    group

omit [IsCancelSMul Γ ℍ] in
theorem relation_trans {u v w : PrimitiveAxis (DeckGroup Γ) univ}
    (h : conjugateOrInverse u.deck v.deck) (k : conjugateOrInverse v.deck w.deck) :
    conjugateOrInverse u.deck w.deck := by
  obtain ⟨b, hb | hb⟩ := h <;> obtain ⟨c, hc | hc⟩ := k
  · refine ⟨c * b, Or.inl ?_⟩
    rw [hc, hb]
    group
  · refine ⟨c * b, Or.inr ?_⟩
    rw [hc, hb]
    group
  · refine ⟨c * b, Or.inr ?_⟩
    rw [hc, hb]
    group
  · refine ⟨c * b, Or.inl ?_⟩
    rw [hc, hb]
    group

/-- The actual original unoriented deck-conjugacy relation on all raw axes. -/
def axisSetoid : Setoid (PrimitiveAxis (DeckGroup Γ) univ) where
  r a b := conjugateOrInverse a.deck b.deck
  iseqv := ⟨relation_refl Γ, relation_symm Γ, relation_trans Γ⟩

/-- Genuine unoriented primitive axial classes of the original SL action. -/
def Primitive := Quotient (axisSetoid Γ)

def classOf (a : PrimitiveAxis (DeckGroup Γ) univ) : Primitive Γ := Quotient.mk _ a

def representative (γ : Primitive Γ) : PrimitiveAxis (DeckGroup Γ) univ := γ.out

omit [IsCancelSMul Γ ℍ] in
theorem class_representative (γ : Primitive Γ) : classOf Γ (representative Γ γ) = γ :=
  Quotient.out_eq γ

omit [IsCancelSMul Γ ℍ] in
theorem class_eq_iff (a b : PrimitiveAxis (DeckGroup Γ) univ) :
    classOf Γ a = classOf Γ b ↔ conjugateOrInverse a.deck b.deck := Quotient.eq

theorem period_class (a : PrimitiveAxis (DeckGroup Γ) univ) :
    (representative Γ (classOf Γ a)).period = a.period := by
  apply primitiveAxis_period_compatible Γ
  exact (class_eq_iff Γ _ _).mp (class_representative Γ (classOf Γ a))

theorem trace_class (a : PrimitiveAxis (DeckGroup Γ) univ) :
    OrbitSurface.projection Γ '' range (representative Γ (classOf Γ a)).axis =
      OrbitSurface.projection Γ '' range a.axis := by
  apply primitiveAxis_projected_trace_compatible_unconditional Γ
  exact (class_eq_iff Γ _ _).mp (class_representative Γ (classOf Γ a))

/-- Length on the actual quotient, independent of the chosen representative. -/
def length (γ : Primitive Γ) : ℝ := (representative Γ γ).period

omit [IsCancelSMul Γ ℍ] in
theorem length_pos (γ : Primitive Γ) : 0 < length Γ γ :=
  (representative Γ γ).period_pos

theorem length_classOf (a : PrimitiveAxis (DeckGroup Γ) univ) :
    length Γ (classOf Γ a) = a.period := period_class Γ a

theorem length_classOf_eq_traceLength (a : PrimitiveAxis (DeckGroup Γ) univ) :
    length Γ (classOf Γ a) =
      traceLength (((deckEquiv Γ).symm a.deck : Γ) : SL(2, ℝ)) := by
  rw [length_classOf, representedAxis_period_eq_traceLength]

/-- Actual projected trace of an unoriented class on the existing OrbitSurface. -/
def trace (γ : Primitive Γ) : Set (OrbitSurface Γ) :=
  OrbitSurface.projection Γ '' range (representative Γ γ).axis

theorem trace_classOf (a : PrimitiveAxis (DeckGroup Γ) univ) :
    trace Γ (classOf Γ a) = OrbitSurface.projection Γ '' range a.axis := trace_class Γ a

end Classes

end WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
