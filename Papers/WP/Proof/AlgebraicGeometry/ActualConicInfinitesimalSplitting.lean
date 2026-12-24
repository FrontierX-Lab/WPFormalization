import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedConicAtlasIff

/-! Laurent splitting and nodal splitting over a square-zero layer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "ι" => algebraMap A B

private def Split (A : Type) [CommRing A] [Algebra A B] (e x y z : B) : Prop :=
  ∃ p q : Polynomial A, e * z = e * (aeval x p + aeval y q)

variable {e x y z w : B} {t : A}

private theorem Split.swap (h : Split A e x y z) : Split A e y x z := by
  obtain ⟨p, q, h⟩ := h
  exact ⟨q, p, by rw [add_comm (aeval y q), h]⟩

private theorem Split.add (h : Split A e x y z) (k : Split A e x y w) :
    Split A e x y (z + w) := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨r, s, k⟩ := k
  exact ⟨p + r, q + s, by rw [mul_add, h, k, map_add, map_add]; ring⟩

private theorem Split.scalar (h : Split A e x y z) (t : A) : Split A e x y (ι t * z) := by
  obtain ⟨p, q, h⟩ := h
  refine ⟨C t * p, C t * q, ?_⟩
  rw [map_mul, map_mul, aeval_C, aeval_C, mul_left_comm, h]
  ring

private theorem Split.left (h : Split A e x y z) (he : e * (x * y) = e * ι t) :
    Split A e x y (x * z) := by
  obtain ⟨p, q, h⟩ := h
  refine ⟨X * (p + C (q.coeff 0)), C t * q.divX, ?_⟩
  have hq := congrArg (aeval y) (X_mul_divX_add q)
  rw [map_add, map_mul, aeval_X, aeval_C] at hq
  rw [map_mul, map_mul, map_add, aeval_X, aeval_C, aeval_C, mul_left_comm e x,
    h, ← hq]
  linear_combination (aeval y q.divX) * he

private theorem split_adjoin (he : e * (x * y) = e * ι t)
    (hz : z ∈ Algebra.adjoin A ({x, y} : Set B)) : Split A e x y z := by
  have hmul : ∀ w, Split A e x y w → Split A e x y (z * w) := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      intro w hw
      rcases hz with rfl | hz
      · exact hw.left he
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact (hw.swap.left (by rw [mul_comm y]; exact he)).swap
    | algebraMap r => exact fun _ h => h.scalar r
    | add a b _ _ ih ih' =>
      intro w hw
      rw [add_mul]
      exact (ih _ hw).add (ih' _ hw)
    | mul a b _ _ ih ih' =>
      intro w hw
      rw [mul_assoc]
      exact ih _ (ih' _ hw)
  have h1 : Split A e x y 1 := ⟨1, 0, by rw [map_one, map_zero, add_zero]⟩
  simpa only [mul_one] using hmul 1 h1

/-- Enough generators on the quotient for the two local coordinates to control
the entire infinitesimal layer. -/
def Generates (A : Type) [CommRing A] [Algebra A B] (e x y : B) : Prop :=
  let f := Ideal.Quotient.mkₐ A (Ideal.span {e})
  Algebra.adjoin A ({f x, f y} : Set (B ⧸ Ideal.span {e})) = ⊤

/-- At the node one uses t = 0. On the overlap of two coordinates t = 1
gives the Laurent splitting needed to correct the transition function. -/
theorem split_layer (h : Generates A e x y) (h₀ : e * e = 0)
    (he : e * (x * y) = e * ι t) (z : B) :
    ∃ p q : Polynomial A, e * z = e * (aeval x p + aeval y q) := by
  let J := Ideal.span {e}
  let f := Ideal.Quotient.mkₐ A J
  let S := Algebra.adjoin A ({x, y} : Set B)
  have htop : ⊤ ≤ S.map f := by
    rw [← show Algebra.adjoin A ({f x, f y} : Set (B ⧸ J)) = ⊤ from h]
    apply Algebra.adjoin_le
    intro b hb
    rcases hb with rfl | hb
    · exact Subalgebra.mem_map.mpr ⟨x, Algebra.mem_adjoin_of_mem (by simp), rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst b
    exact Subalgebra.mem_map.mpr ⟨y, Algebra.mem_adjoin_of_mem (by simp), rfl⟩
  obtain ⟨w, hw, hf⟩ := Subalgebra.mem_map.mp (htop (show f z ∈ ⊤ from trivial))
  have hJ : w - z ∈ Ideal.span {e} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (w - z) = 0
    rw [map_sub, hf, sub_self]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hJ
  have hd' : e * w = e * z := by
    rw [← sub_eq_zero, ← mul_sub, hd, ← mul_assoc, h₀, zero_mul]
  obtain ⟨p, q, hp⟩ := split_adjoin he hw
  exact ⟨p, q, hd'.symm.trans hp⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
