import Papers.WP.Proof.External.Classical.ActualIndependentLinearSection

/-! Countable algebraically closed fields of definition inside a fixed
algebraically closed field. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations.Hyperplane

variable {E : Type} [Field E] [CharZero E]

theorem countable_generated_field {t : Set E} (ht : t.Countable) :
    Countable (Subfield.closure t) := by
  let _ : Countable t := ht.to_subtype
  let f := (MvPolynomial.aeval (R := ℚ) (Subtype.val : t → E)).toRingHom
  have hf : Subring.closure t ≤ f.range := by
    apply Subring.closure_le.mpr
    intro x hx
    exact RingHom.mem_range.mpr ⟨MvPolynomial.X (⟨x, hx⟩ : t), MvPolynomial.aeval_X _ _⟩
  have hc := Set.countable_range fun p : MvPolynomial t ℚ × MvPolynomial t ℚ => f p.1 / f p.2
  apply Set.countable_coe_iff.mpr
  apply hc.mono
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨p, rfl⟩ := RingHom.mem_range.mp (hf ha)
  obtain ⟨q, rfl⟩ := RingHom.mem_range.mp (hf hb)
  exact ⟨(p, q), rfl⟩

/-- The relative algebraic closure of the generated subfield inside the
ambient field remains countable. -/
theorem countable_closed_field [IsAlgClosed E] {t : Set E} (ht : t.Countable) :
    ∃ K : Subfield E, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
  let k := Subfield.closure t
  let _ : Countable k := countable_generated_field ht
  let L := algebraicClosure k E
  refine ⟨L.toSubfield, ?_, ?_, ?_⟩
  · change Countable L
    apply Set.countable_coe_iff.mpr
    exact (Algebraic.countable k E).mono fun _ hx => mem_algebraicClosure_iff.mp hx
  · change IsAlgClosed L
    exact IsAlgClosure.isAlgClosed k
  · intro x hx
    exact L.algebraMap_mem (⟨x, Subfield.subset_closure hx⟩ : k)

theorem countable_products {A : Type} [CommRing A] {s : Set A} (hs : s.Countable) :
    (↑(Submonoid.closure s) : Set A).Countable := by
  let _ : Countable s := hs.to_subtype
  have hc := Set.countable_range fun l : List s => (l.map Subtype.val).prod
  apply hc.mono
  intro a ha
  induction ha using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l ++ m, by simp⟩

end WP.NefFoundations.Hyperplane
