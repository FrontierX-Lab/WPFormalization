import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneStablePowerDeterminant

/-! Pullback of the transition unit on every affine scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T : Type} [CommRing R] [CommRing T] {g n d r s t : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

private theorem specialize_record {A B A' B' : Type} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra R B] [Algebra T B']
    {x : Fin r → A} {y : Fin s → B} {x' : Fin r → A'} {y' : Fin s → B'}
    {e : A →+* B} {e' : A' →+* B'} {M : Matrix (Fin s) (Fin r) R}
    {N : Matrix (Fin s) (Fin r) T} (h : Records x y e M) (k : Records x' y' e' N)
    (a : R →+* T) (p : A →+* A') (q : B →+* B')
    (hx : ∀ i, x' i = p (x i)) (hy : ∀ j, y' j = q (y j))
    (hq : ∀ c, q (algebraMap R B c) = algebraMap T B' (a c))
    (he : q.comp e = e'.comp p) (hi : LinearIndependent T y') :
    N = M.map a := by
  refine k.unique ?_ hi
  rw [funext hx, funext hy]
  exact h.specialize a p q e' hq he

abbrev changedIso {X Z : Scheme.{0}} {U V : StableMarkedCurveFamily X g n}
    (a : U ≅ V) (p : Z ⟶ X) :
    cartesianStableFamily U p ≅ cartesianStableFamily V p :=
  (cartesianStableFamilyFunctor p).mapIso a

namespace SectionBasis

variable (x : SectionBasis F d r) (y : SectionBasis G d s)
    (a : F ≅ G) (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (X : SectionBasis (cartesianStableFamily F p) d r)
    (Y : SectionBasis (cartesianStableFamily G p) d s)
    (hx : ∀ i, X.val i = pull F p (x.val i))
    (hy : ∀ i, Y.val i = pull G p (y.val i))

include hx hy in
theorem matrix_pull :
    X.matrix Y (changedIso a p) = (x.matrix y a).map (Spec.preimage p).hom := by
  have h : (pull G p).comp (forward a) = (forward (changedIso a p)).comp (pull F p) :=
    by
      unfold changedIso
      exact pull_forward F p a
  refine specialize_record (R := R) (T := T) (A := ringOf F) (B := ringOf G)
    (A' := ringOf (cartesianStableFamily F p)) (B' := ringOf (cartesianStableFamily G p))
    (x.records y a) (X.records Y (changedIso a p))
    (Spec.preimage p).hom (pull F p) (pull G p) hx hy ?_ h Y.independent
  intro c
  have hc := pull_scalar G p c
  dsimp +instances only [ringOf, actualStableLogarithmicSectionAlgebra_arbitraryBase] at hc ⊢
  exact hc

include hx hy in
theorem factor_pull :
    (Spec.preimage p).hom (x.factor y a) = X.factor Y (changedIso a p) := by
  by_cases hr : r = s
  · subst s
    rw [factor_same, factor_same, matrix_pull x y a p X Y hx hy, RingHom.map_det]
    rfl
  simp [factor, hr]

include hx hy in
theorem unit_pull :
    Units.map (Spec.preimage p).hom.toMonoidHom (x.unit y a) = X.unit Y (changedIso a p) :=
  Units.ext (x.factor_pull y a p X Y hx hy)

end SectionBasis

end WP.AlgebraicGeometry.MarkedCurves.Deligne
