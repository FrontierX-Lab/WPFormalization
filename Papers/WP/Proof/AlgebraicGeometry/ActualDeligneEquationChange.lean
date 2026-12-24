import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneKoszulRestrictions

/-! Moving the equation of a divisor through the determinant with an auxiliary equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
variable {a b m' t : ℕ} {C : Cut F a k} {D : Cut F b l} {x : SectionBasis F d r}
    (p : Columns C x m) (q : Columns D x m')

/-- Ordered disjoint cuts. The two nonvanishing products determine the unit
that occurs when the order of restriction is reversed. -/
structure Apart (C : Cut F a k) (D : Cut F b l) : Prop where
  left : IsUnit (along C D)
  right : IsUnit (along D C)

def Apart.ratio (h : Apart C D) : Rˣ := h.left.unit / h.right.unit

theorem mixed_joint (h : b + m = t) (h' : a + m' = t)
    (y : SectionBasis F m (r + k)) (w : Columns D y t) (z : Columns C q.frame t) :
    along D C = joint (rotate r k l) w.frame z.frame *
      (p.frame.factor y (Iso.refl F) * along C D) := by
  obtain ⟨M, hM, hdet⟩ := mixed_det p q h h' y w
  obtain ⟨N, hN, hdet'⟩ := mixed_det q p h' h q.frame z
  rw [SectionBasis.factor_id, one_mul] at hdet'
  have he := w.frame.records z.frame (Iso.refl F)
  rw [forward_id] at he
  rw [← hdet', ← hdet, rotate_det _ (rotate_mixed p q) z.frame.independent hM hN he]
  rfl

variable {C' : Cut F a k} (p' : Columns C' x m)

theorem change (h : b + m = t) (h' : a + m' = t)
    (w : Columns D p'.frame t) (z : Columns C q.frame t) (z' : Columns C' q.frame t)
    (u : Apart C D) (v : Apart C' D) :
    z.frame.unit z'.frame (Iso.refl F) =
      p.frame.unit p'.frame (Iso.refl F) * (u.ratio / v.ratio) := by
  have hp := mixed_joint p q h h' p'.frame w z
  have hp' := mixed_joint p' q h h' p'.frame w z'
  rw [joint_comp _ _ z.frame, SectionBasis.factor_id, one_mul] at hp'
  rw [Apart.ratio, Apart.ratio, div_eq_mul_inv (u.left.unit / u.right.unit), inv_div,
    div_mul_div_comm, ← mul_div_assoc, eq_div_iff_mul_eq']
  apply Units.ext
  change z.frame.factor z'.frame (Iso.refl F) * (along D C * along C' D) =
    p.frame.factor p'.frame (Iso.refl F) * (along C D * along D C')
  rw [hp, hp']
  ac_rfl

theorem upper_independent {y : SectionBasis F d s}
    (a₁ : Columns C x m) (b₁ : Columns C' x m)
    (a₂ : Columns C y m) (b₂ : Columns C' y m) :
    a₁.frame.unit b₁.frame (Iso.refl F) = a₂.frame.unit b₂.frame (Iso.refl F) := by
  have aux (L : Cut F a k) : Transport L L (Iso.refl F) 1 (fun _ => 1) := by
    constructor
    · simp [forward_id]
    · intro i j f _
      simp [forward_id]
  have ha := (aux C).factor a₁ a₂
  have hb := (aux C').factor b₁ b₂
  refine mul_left_cancel (a := b₁.frame.unit b₂.frame (Iso.refl F)) ?_
  rw [← SectionBasis.unit_comp, hb, ← ha, mul_comm _ (a₂.frame.unit _ _),
    ← SectionBasis.unit_comp]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
