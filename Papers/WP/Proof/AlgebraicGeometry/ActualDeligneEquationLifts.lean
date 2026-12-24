import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGeometricLifting
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCorrectionSpecialization

/-! Lift all four equations and all four auxiliary lists of columns
simultaneously. No conditions are imposed on the fibres away from the centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

structure Terms (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (k m : ℕ) where
  c : ringOf F
  q : ringOf F
  h : ringOf F
  i : ringOf F
  hc : c ∈ actualStablePowerPiece F 3
  hq : q ∈ actualStablePowerPiece F 2
  hh : h ∈ actualStablePowerPiece F 3
  hi : i ∈ actualStablePowerPiece F 2
  v : Fin k → ringOf F
  v' : Fin k → ringOf F
  w : Fin m → ringOf F
  w' : Fin m → ringOf F
  hv : ∀ j, v j ∈ actualStablePowerPiece F 5
  hv' : ∀ j, v' j ∈ actualStablePowerPiece F 6
  hw : ∀ j, w j ∈ actualStablePowerPiece F 5
  hw' : ∀ j, w' j ∈ actualStablePowerPiece F 6

variable {T : Type} [CommRing T] {u : ℕ}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (φ : R →+* T) (σ : ringOf F →+* ringOf G)
    (hσ : ∀ c, σ (algebraMap R (ringOf F) c) = algebraMap T (ringOf G) (φ c))

def Terms.reads (L : Terms F k m) {X : Triple G} (p : Data X k m)
    (H : Cut G 3 l) (I : Cut G 2 u) : Prop :=
  σ L.c = p.cubic.eqn ∧ σ L.q = p.quad.eqn ∧ σ L.h = H.eqn ∧ σ L.i = I.eqn

include hσ in
theorem lift_terms (hz : Function.Surjective φ)
    {x : SectionBasis F 2 d} {y : SectionBasis G 2 d} (h₂ : ∀ i, σ (x.val i) = y.val i)
    {x' : SectionBasis F 3 r} {y' : SectionBasis G 3 r} (h₃ : ∀ i, σ (x'.val i) = y'.val i)
    {f : SectionBasis F 5 s} {f' : SectionBasis G 5 s} (h₅ : ∀ i, σ (f.val i) = f'.val i)
    {j : SectionBasis F 6 t} {j' : SectionBasis G 6 t} (h₆ : ∀ i, σ (j.val i) = j'.val i)
    {X : Triple G} (p : Data X k m) (H : Cut G 3 l) (I : Cut G 2 u) :
    ∃ L : Terms F k m, L.reads σ p H I ∧
      σ ∘ L.v = trailing p.c5 ∧ σ ∘ L.v' = trailing p.c6 ∧
      σ ∘ L.w = trailing p.q5 ∧ σ ∘ L.w' = trailing p.q6 := by
  have h2 := (grade_specialization φ σ hσ h₂).2 hz
  have h3 := (grade_specialization φ σ hσ h₃).2 hz
  have h5 := (grade_specialization φ σ hσ h₅).2 hz
  have h6 := (grade_specialization φ σ hσ h₆).2 hz
  obtain ⟨c,hc,ec⟩ := h3 _ p.cubic.grade
  obtain ⟨q,hq,eq⟩ := h2 _ p.quad.grade
  obtain ⟨h,hh,eh⟩ := h3 _ H.grade
  obtain ⟨i,hi,ei⟩ := h2 _ I.grade
  choose v hv ev using fun a => h5 _ (trailing_mem p.c5 a)
  choose v' hv' ev' using fun a => h6 _ (trailing_mem p.c6 a)
  choose w hw ew using fun a => h5 _ (trailing_mem p.q5 a)
  choose w' hw' ew' using fun a => h6 _ (trailing_mem p.q6 a)
  exact ⟨⟨c,q,h,i,hc,hq,hh,hi,v,v',w,w',hv,hv',hw,hw'⟩,⟨ec,eq,eh,ei⟩,
    funext ev,funext ev',funext ew,funext ew'⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
