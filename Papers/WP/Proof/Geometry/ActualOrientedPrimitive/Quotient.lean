import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Raw

/-! The actual oriented quotient uses only deck conjugacy on the original
raw axes. Its map to the pre-existing unoriented quotient is proved two-to-one. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.Geometry.ActualOrientedPrimitive
open WP.External.HyperbolicPacking
open HyperbolicModel HyperbolicModel.PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ))

/-- Only conjugacy; inversion is deliberately absent. -/
def axisSetoid : Setoid (PrimitiveAxis (DeckGroup Γ) univ) where
  r u v := ∃ b : DeckGroup Γ, v.deck = b * u.deck * b⁻¹
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact ⟨1, by simp⟩
    · rintro u v ⟨b, hb⟩
      refine ⟨b⁻¹, ?_⟩
      rw [hb]
      group
    · rintro u v w ⟨b, hb⟩ ⟨c, hc⟩
      refine ⟨c * b, ?_⟩
      rw [hc, hb]
      group

/-- Genuine oriented primitive classes of the same actual SL deck action. -/
def Primitive := Quotient (axisSetoid Γ)

def classOf (u : PrimitiveAxis (DeckGroup Γ) univ) : Primitive Γ := Quotient.mk _ u

lemma class_eq_iff (u v : PrimitiveAxis (DeckGroup Γ) univ) :
    classOf Γ u = classOf Γ v ↔ ∃ b : DeckGroup Γ, v.deck = b * u.deck * b⁻¹ := Quotient.eq

/-- Inverting the actual deck element descends to oriented classes. -/
def reverse : Primitive Γ → Primitive Γ :=
  Quotient.map (reverseAxis Γ) (by
    rintro u v ⟨b, hb⟩
    refine ⟨b, ?_⟩
    simpa only [reverseAxis_deck, mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hb)

@[simp] theorem reverse_classOf (u : PrimitiveAxis (DeckGroup Γ) univ) :
    reverse Γ (classOf Γ u) = classOf Γ (reverseAxis Γ u) := rfl

@[simp] theorem reverse_reverse (u : Primitive Γ) : reverse Γ (reverse Γ u) = u := by
  refine Quotient.inductionOn u ?_
  intro a
  change classOf Γ (reverseAxis Γ (reverseAxis Γ a)) = classOf Γ a
  rw [reverseAxis_reverse]

/-- Forget only the orientation, into the existing actual unoriented quotient. -/
def forget : Primitive Γ → Classes.Primitive Γ :=
  Quotient.map id (by
    rintro u v ⟨b, hb⟩
    exact ⟨b, Or.inl hb⟩)

@[simp] theorem forget_classOf (u : PrimitiveAxis (DeckGroup Γ) univ) :
    forget Γ (classOf Γ u) = Classes.classOf Γ u := rfl

@[simp] theorem forget_reverse (u : Primitive Γ) : forget Γ (reverse Γ u) = forget Γ u := by
  refine Quotient.inductionOn u ?_
  intro a
  apply (Classes.class_eq_iff Γ _ _).mpr
  exact ⟨1, Or.inr (by simp)⟩

/-- The exact ambiguity of forgetting orientation, proved on the original
quotient relation, rather than stipulated using a product with two points. -/
theorem forget_eq_iff (u v : Primitive Γ) :
    forget Γ u = forget Γ v ↔ u = v ∨ u = reverse Γ v := by
  refine Quotient.inductionOn₂ u v ?_
  intro a b
  change Classes.classOf Γ a = Classes.classOf Γ b ↔
    classOf Γ a = classOf Γ b ∨ classOf Γ a = classOf Γ (reverseAxis Γ b)
  rw [Classes.class_eq_iff, class_eq_iff, class_eq_iff]
  constructor
  · rintro ⟨c, hc | hc⟩
    · exact Or.inl ⟨c, hc⟩
    · refine Or.inr ⟨c, ?_⟩
      simpa only [reverseAxis_deck, mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hc
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, Or.inl hc⟩
    · refine ⟨c, Or.inr ?_⟩
      simpa only [reverseAxis_deck, mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hc

variable [hfree : IsCancelSMul Γ ℍ]

/-- Reversal has no fixed point, by the actual-axis midpoint argument. -/
theorem reverse_ne (u : Primitive Γ) : reverse Γ u ≠ u := by
  refine Quotient.inductionOn u ?_
  intro a heq
  obtain ⟨b, hb⟩ := (class_eq_iff Γ (reverseAxis Γ a) a).mp heq
  apply raw_not_conjugate_inverse Γ a b
  have hi := congrArg Inv.inv hb
  simpa only [reverseAxis_deck, mul_inv_rev, inv_inv, mul_assoc] using hi.symm

/-- The original geometric primitive length on the oriented class. -/
def length (u : Primitive Γ) : ℝ := Classes.length Γ (forget Γ u)

/-- The whole existing projected geodesic trace, not a chosen point. -/
def trace (u : Primitive Γ) : Set (OrbitSurface Γ) := Classes.trace Γ (forget Γ u)

@[simp] theorem length_classOf (u : PrimitiveAxis (DeckGroup Γ) univ) :
    length Γ (classOf Γ u) = u.period := Classes.length_classOf Γ u

@[simp] theorem trace_classOf (u : PrimitiveAxis (DeckGroup Γ) univ) :
    trace Γ (classOf Γ u) = OrbitSurface.projection Γ '' range u.axis := Classes.trace_classOf Γ u

omit hfree in
@[simp] theorem length_reverse (u : Primitive Γ) : length Γ (reverse Γ u) = length Γ u := by
  simp only [length, forget_reverse]

omit hfree in
@[simp] theorem trace_reverse (u : Primitive Γ) : trace Γ (reverse Γ u) = trace Γ u := by
  simp only [trace, forget_reverse]

omit hfree in
theorem length_pos (u : Primitive Γ) : 0 < length Γ u := Classes.length_pos Γ (forget Γ u)

end WP.Geometry.ActualOrientedPrimitive
