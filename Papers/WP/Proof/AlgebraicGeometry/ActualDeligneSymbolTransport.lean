import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSymbolWeight

/-! Transport the actual sections and restriction evaluations along a marked isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable (a : F ≅ G)

private theorem mem (f : ringOf F) :
    marked a f ∈ actualStablePowerPiece G d ↔ f ∈ actualStablePowerPiece F d := by
  have h := forward_mem (d := d) a f
  rw [← marked_map] at h
  exact h

namespace Cut

variable (C : Cut F d k)

def move : Cut G d k where
  eqn := marked a C.eqn
  grade := (mem a _).mpr C.grade
  eval i := (C.eval i).comp (marked a).symm.toAlgHom
  vanishes i := by
    change C.eval i ((marked a).symm (marked a C.eqn)) = 0
    rw [AlgEquiv.symm_apply_apply, C.vanishes]

private theorem coe {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (f : A) : e.toRingEquiv.toRingHom f = e f := rfl

private theorem apply_forward (f : ringOf F) : forward a f = marked a f := by
  rw [← marked_map]
  exact coe (marked a) f

theorem transport : Transport C (C.move a) a 1 (fun _ => 1) := by
  constructor
  · rw [Units.val_one, one_smul, apply_forward]
    rfl
  · intro i m' f _
    rw [apply_forward]
    change C.eval i ((marked a).symm (marked a f)) = (↑(1 : Rˣ) : R) ^ m' * C.eval i f
    rw [AlgEquiv.symm_apply_apply, Units.val_one, one_pow, one_mul]

theorem restrict_move (w : ringOf F) : (C.move a).restrict (marked a w) = C.restrict w := by
  funext i
  change C.eval i ((marked a).symm (marked a w)) = C.eval i w
  rw [AlgEquiv.symm_apply_apply]

end Cut

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A ≃ₐ[R] B) {s : A}

private theorem equiv_regular (h : IsLeftRegular s) : IsLeftRegular (f s) := by
  intro x y
  obtain ⟨u, rfl⟩ := f.surjective x
  obtain ⟨v, rfl⟩ := f.surjective y
  intro e
  change f s * f u = f s * f v at e
  rw [← map_mul, ← map_mul] at e
  exact congrArg f (h (f.injective e))

variable {U T : Submodule R A} {V W : Submodule R B}
    {p : A →ₗ[R] (Fin k → R)} {q : B →ₗ[R] (Fin k → R)}
    (h : ∀ x, f x ∈ V ↔ x ∈ U) (j : ∀ x, f x ∈ W ↔ x ∈ T) (hp : ∀ x, q (f x) = p x)

include h j hp in
private theorem recover
    (e : ∀ z ∈ T, p z = 0 → ∃ w ∈ U, s * w = z) :
    ∀ z ∈ W, q z = 0 → ∃ w ∈ V, f s * w = z := by
  intro z hz hzero
  obtain ⟨u, rfl⟩ := f.surjective z
  rw [hp] at hzero
  obtain ⟨w, hw, he⟩ := e _ ((j u).mp hz) hzero
  exact ⟨f w, (h _).mpr hw, (map_mul f _ _).symm.trans (congrArg f he)⟩

include j hp in
private theorem onto (e : ∀ v, ∃ z ∈ T, p z = v) : ∀ v, ∃ z ∈ W, q z = v := by
  intro v
  obtain ⟨w, hw, he⟩ := e v
  exact ⟨f w, (j _).mpr hw, (hp w).trans he⟩

end

theorem Good.move {C : Cut F d k} (h : Good C) : Good (C.move a) where
  regular := equiv_regular (marked a) h.regular
  exact m h₂ h₆ := by
    have he := h.exact m h₂ h₆
    refine ⟨?_, ?_⟩
    · exact recover (marked a) (mem (d := m) a) (mem (d := d + m) a)
        (C.restrict_move a) he.recover
    · exact onto (marked a) (mem (d := d + m) a) (C.restrict_move a) he.onto

namespace Data

variable {x : Triple F} (y : Triple G) (p : Data x k l)
    (hc : Good p.cubic) (hq : Good p.quad)

def move : Data y k l where
  cubic := p.cubic.move a
  quad := p.quad.move a
  c5 := ((hc.move a).columns y.two rfl (by decide) (by decide)).some
  c6 := ((hc.move a).columns y.three rfl (by decide) (by decide)).some
  q5 := ((hq.move a).columns y.three rfl (by decide) (by decide)).some
  q6 := ((hq.move a).columns y.four rfl (by decide) (by decide)).some

theorem moved : x.transition y a = (p.move a y hc hq).adjust / p.adjust := by
  simpa using p.transition_fixed (p.move a y hc hq) (p.cubic.transport a) (p.quad.transport a)

end Data

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
