import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitBlock
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFiniteValues

/-! The product of the incoming evaluation and the symbol correction
is a quotient of regular determinants in the original graded pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {d' r' w y u e : ℕ} {C : Cut F a k}
    {x : SectionBasis F d r} {x' : SectionBasis F d' r'}
    (B : SectionBasis F 5 s) (B' : SectionBasis F 6 t) (A : SectionBasis F 8 u)
    (z : SectionBasis F e w) {D : Cut F 3 l} {E : Cut F 2 y}

def trailing (p : Columns C x m) (i : Fin k) := p.frame.val (Fin.natAdd r i)

theorem trailing_mem (p : Columns C x m) (i) : trailing p i ∈ actualStablePowerPiece F m :=
  p.frame.mem _

theorem blocks_unit [Nontrivial R] (p : Columns C x 5) (q : Columns C x' 6)
    (h : Columns C z 8) (i : Apart C D) (j : Apart C E) :
    IsUnit (numerator B' A z (trailing p) (trailing q) x' C.eqn D.eqn) ∧
    IsUnit (denominator B A z (trailing p) (trailing q) x C.eqn E.eqn) := by
  have hp : (values C (trailing p)).det = 1 := values_last p
  have hq : (values C (trailing q)).det = 1 := values_last q
  rw [denominator, numerator, minor p B _ (trailing_mem p), minor q B' _ (trailing_mem q),
    minor_up h A _ (trailing_mem p) (D := D) rfl,
    minor_up h A _ (trailing_mem q) (D := E) rfl, hp, hq, mul_one, mul_one, mul_one, mul_one]
  exact ⟨((Units.isUnit _).mul i.right).mul (Units.isUnit _),
    ((Units.isUnit _).mul j.right).mul (Units.isUnit _)⟩

private theorem quotient (z : SectionBasis F d w) (w : SectionBasis F d l) :
    x.unit w (Iso.refl F) / z.unit w (Iso.refl F) = x.unit z (Iso.refl F) := by
  rw [div_eq_iff_eq_mul', ← SectionBasis.unit_comp, Iso.refl_trans]

section General

variable (f : SectionBasis F 5 s) (j : SectionBasis F 6 t) (a₈ : SectionBasis F 8 u)
    (v v' : Fin k → ringOf F) (w w' : Fin m → ringOf F)

def above (X : Triple F) (c q h i : ringOf F) :=
  numerator j a₈ f v v' X.three c h * denominator f a₈ j w w' X.three q i

def below (X : Triple F) (c q h i : ringOf F) :=
  denominator f a₈ f v v' X.two c i * numerator j a₈ j w w' X.four q h

end General

section Complex

open WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

variable {G : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    {X : Triple G} {p : Data X k m} {H : Cut G 3 l} {I : Cut G 2 y}
    (f : SectionBasis G 5 s) (j : SectionBasis G 6 t) (a₈ : SectionBasis G 8 u)
    (v v' : Fin k → ringOf G) (w w' : Fin m → ringOf G)

theorem corrected (h : p.Allowed H I)
    (hv : ∀ i, v i ∈ actualStablePowerPiece G 5)
    (hv' : ∀ i, v' i ∈ actualStablePowerPiece G 6)
    (hw : ∀ i, w i ∈ actualStablePowerPiece G 5)
    (hw' : ∀ i, w' i ∈ actualStablePowerPiece G 6) :
    ((p.adjust * incoming h : ℂˣ) : ℂ) *
        below f j a₈ v v' w w' X p.cubic.eqn p.quad.eqn H.eqn I.eqn =
      above f j a₈ v v' w w' X p.cubic.eqn p.quad.eqn H.eqn I.eqn := by
  obtain ⟨hC⟩ := h.cubic.columns f (m := 8) rfl (by decide) (by decide)
  obtain ⟨hQ⟩ := h.quad.columns j (m := 8) rfl (by decide) (by decide)
  have ht := blocks f j a₈ f v v' p.c5 p.c6 hv hv' hC h.cc h.cq
  have hs := blocks f j a₈ j w w' p.q5 p.q6 hw hw' hQ h.qc h.qq
  let c := p.c6.frame.unit j (Iso.refl G) / p.c5.frame.unit f (Iso.refl G) *
    (h.cc.right.unit / h.cq.right.unit)
  let q := p.q6.frame.unit j (Iso.refl G) / p.q5.frame.unit f (Iso.refl G) *
    (h.qc.right.unit / h.qq.right.unit)
  have he : p.adjust * incoming h = c / q := by
    dsimp [c,q]
    rw [← div_mul_div_comm, div_div_div_comm, quotient, quotient]
    rfl
  rw [above, below, ← ht, ← hs, he]
  rw [mul_left_comm _ (q : ℂ), ← mul_assoc, ← Units.val_mul, div_mul_cancel, ← mul_assoc]

theorem below_ne (h : p.Allowed H I) :
    below f j a₈ (trailing p.c5) (trailing p.c6) (trailing p.q5) (trailing p.q6)
      X p.cubic.eqn p.quad.eqn H.eqn I.eqn ≠ 0 := by
  obtain ⟨hC⟩ := h.cubic.columns f (m := 8) rfl (by decide) (by decide)
  obtain ⟨hQ⟩ := h.quad.columns j (m := 8) rfl (by decide) (by decide)
  exact mul_ne_zero
    (blocks_unit f j a₈ f p.c5 p.c6 hC h.cc h.cq).2.ne_zero
    (blocks_unit f j a₈ j p.q5 p.q6 hQ h.qc h.qq).1.ne_zero

end Complex

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
