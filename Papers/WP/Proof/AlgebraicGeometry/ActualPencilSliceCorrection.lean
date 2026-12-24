import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceSocle

/-! Tangent coordinates selected on the parameter space of marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {K R S B : Type} [Field K] [CommRing R] [CommRing S] [CommRing B]
    (a : R →+* S) (w : S →+* K)

namespace Socle

variable {A : Type} [CommRing A] [IsLocalRing A] (E : Socle K A)
    (t : S →+* A) (D : tangent a (E.ρ.comp t))

def translate : S →+* A where
  toFun y := t y + E.η (D.val y)
  map_zero' := by
    have h := D.property.2.2 0
    rw [map_zero] at h
    simp [h]
  map_one' := by
    have h := D.property.2.2 1
    rw [map_one] at h
    simp [h]
  map_add' x y := by rw [map_add, D.property.1, map_add, add_add_add_comm]
  map_mul' x y := by rw [map_mul, D.property.2.1, E.product]; rfl

theorem translate_base : (translate a E t D).comp a = t.comp a := by
  apply RingHom.ext
  intro x
  change t (a x) + E.η (D.val (a x)) = _
  rw [D.property.2.2, map_zero, add_zero]
  rfl

theorem translate_reduction : E.q.comp (translate a E t D) = E.q.comp t := by
  apply RingHom.ext
  intro x
  change E.q (t x + E.η (D.val x)) = _
  rw [map_add, E.killed, add_zero]
  rfl

theorem displacement (t' : S →+* A) (ha : t'.comp a = t.comp a)
    (hq : E.q.comp t' = E.q.comp t) :
    ∃ d : tangent a (E.ρ.comp t), t' = translate a E t d := by
  choose d hd using fun z => E.diff (show E.q (t' z) = E.q (t z) from DFunLike.congr_fun hq z)
  have hd₁ (x y : S) : d (x + y) = d x + d y := by
    apply E.injective
    apply add_left_cancel (a := t (x + y))
    rw [← hd, map_add, hd x, hd y, map_add, map_add, add_add_add_comm]
  have hd₂ (x y : S) : d (x * y) = E.ρ (t x) * d y + d x * E.ρ (t y) := by
    apply E.injective
    apply add_left_cancel (a := t (x * y))
    rw [← hd, map_mul, hd x, hd y, E.product, map_mul]
  have hd₃ (x : R) : d (a x) = 0 := by
    apply E.injective
    apply add_left_cancel (a := t (a x))
    rw [← hd, map_zero, add_zero]
    exact DFunLike.congr_fun ha x
  exact ⟨⟨d, hd₁, hd₂, hd₃⟩, RingHom.ext hd⟩

end Socle

variable {ι : Type} {x : ι → S} {a w}

/-- A choice of tangent coordinates rigidifies every small-extension lift. -/
theorem Coordinates.correct (h : Coordinates a w x)
    {A : Type} [CommRing A] [IsLocalRing A] (E : Socle K A) (t : S →+* A)
    (ht : E.ρ.comp t = w) (r : ι → A) (hr : ∀ i, E.q (r i) = E.q (t (x i))) :
    ∃! l : S →+* A, l.comp a = t.comp a ∧ E.q.comp l = E.q.comp t ∧
      ∀ i, l (x i) = r i := by
  subst w
  choose k hk using fun i => E.diff (hr i)
  obtain ⟨D, hD, hu⟩ := h k
  refine ⟨Socle.translate a E t D, ⟨Socle.translate_base a E t D, Socle.translate_reduction a E t D,
    fun i => ?_⟩, ?_⟩
  · change t _ + E.η (D.val (x i)) = _
    rw [hD, hk]
  rintro l ⟨hl, hq, h₁⟩
  obtain ⟨d, rfl⟩ := Socle.displacement a E t l hl hq
  apply congrArg (Socle.translate a E t)
  apply hu
  intro i
  apply E.injective
  exact add_left_cancel ((h₁ i).trans (hk i))

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
