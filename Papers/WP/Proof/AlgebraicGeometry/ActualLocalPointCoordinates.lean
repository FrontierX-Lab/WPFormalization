import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSoclePullback
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalTestRegularFunction
import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso

/-! Coordinates of first-order displacements on the local test points of
a scheme. The tangent coefficient of a polynomial chart is a polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open WP.Geometry.NonzeroProjectiveLine
open scoped DualNumber WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.ActualLocalPointDisplacement

private theorem arrow_comp {A C D : Type} [CommRing A] [CommRing C] [CommRing D]
    (u : A →+* C) (v : C →+* D) :
    actualSocleArrow (v.comp u) = actualSocleArrow v ≫ actualSocleArrow u :=
  Spec.map_comp _ _

private theorem surj (C : Type) [CommRing C] :
    Surjective (actualSocleArrow (fstHom C C C).toRingHom) := by
  constructor
  intro P
  let g := (fstHom C C C).toRingHom
  change P ∈ Set.range (PrimeSpectrum.comap g)
  rw [range_comap_of_surjective C g (fun a => ⟨inl a, rfl⟩), PrimeSpectrum.mem_zeroLocus]
  intro a ha
  have hz : a.fst = 0 := ha
  have hs : a * a = 0 := by
    apply TrivSqZeroExt.ext
    · simp only [fst_mul, hz, zero_mul, fst_zero]
    · simp only [DualNumber.snd_mul, hz, zero_mul, mul_zero, add_zero, snd_zero]
  exact (P.isPrime.mem_or_mem_of_mul_eq_zero hs).elim id id

section Chart

variable {X Z : Scheme.{0}} {p : X ⟶ Z} (d : ActualLocalPointDisplacement p)
    {A C : Type} [CommRing A] [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i] (f : A →+* C)

private theorem exists_coordinate : ∃ g : A →+* C[ε],
    actualSocleArrow g ≫ i = d.lift (actualSocleArrow f ≫ i) := by
  let w := actualSocleArrow f ≫ i
  have hs : Set.range (d.lift w) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := (surj C).1 z
    rw [← Scheme.Hom.comp_apply, d.reduction]
    exact ⟨actualSocleArrow f t, rfl⟩
  let k := IsOpenImmersion.lift i (d.lift w) hs
  refine ⟨(Spec.preimage k).hom, ?_⟩
  change Spec.map (Spec.preimage k) ≫ i = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

/-- Read a lifted local point in the same original affine chart. -/
def coordinate : A →+* C[ε] := (exists_coordinate d i f).choose

theorem coordinate_spec :
    actualSocleArrow (d.coordinate i f) ≫ i = d.lift (actualSocleArrow f ≫ i) :=
  (exists_coordinate d i f).choose_spec

theorem coordinate_fst (z : A) : (d.coordinate i f z).fst = f z := by
  have h : actualSocleArrow ((fstHom C C C).toRingHom.comp (d.coordinate i f)) =
      actualSocleArrow f := by
    apply (cancel_mono i).mp
    rw [arrow_comp, Category.assoc, d.coordinate_spec, d.reduction]
  exact ConcreteCategory.congr_hom (Spec.map_injective h) z

theorem coordinate_snd_natural {D : Type} [CommRing D] [_root_.IsReduced D] [IsLocalRing D]
    (v : C →+* D) (z : A) :
    v (d.coordinate i f z).snd = (d.coordinate i (v.comp f) z).snd := by
  have h : actualSocleArrow ((actualSocleDualMap v).comp (d.coordinate i f)) =
      actualSocleArrow (d.coordinate i (v.comp f)) := by
    apply (cancel_mono i).mp
    rw [arrow_comp, Category.assoc, d.coordinate_spec, d.natural, d.coordinate_spec,
      arrow_comp, Category.assoc]
  exact congrArg TrivSqZeroExt.snd (ConcreteCategory.congr_hom (Spec.map_injective h) z)

/-- For an integral affine chart the displacement coefficient of every
regular function is itself a single regular function. -/
theorem coordinate_regular [IsDomain A] (z : A) :
    ∃ h : A, ∀ {R : Type} [CommRing R] [_root_.IsReduced R] [IsLocalRing R] (f : A →+* R),
      (d.coordinate i f z).snd = f h :=
  actualLocalTestRegularFunction (fun f => (d.coordinate i f z).snd)
    (fun f v => d.coordinate_snd_natural i f v z)

end Chart

open Polynomial

variable {K : Type} [Field K] (d : ActualLocalPointDisplacement (lineStructureMorphism K))
    (b : Bool) {R : Type} [CommRing R] [_root_.IsReduced R] [IsLocalRing R]
    (f : K[X] →+* R)

/-- The single coordinate on the affine chart detects whether the
infinitesimal lift is constant over its ground map. -/
theorem line_constant_iff :
    d.lift (actualSocleArrow f ≫ linePolynomialChart K b) =
        Spec.algebraMap R R[ε] ≫ actualSocleArrow f ≫ linePolynomialChart K b ↔
      (d.coordinate (linePolynomialChart K b) f X).snd = 0 := by
  let i := linePolynomialChart K b
  let g := d.coordinate i f
  let u := algebraMap R R[ε]
  have hc : g.comp Polynomial.C = (u.comp f).comp Polynomial.C := by
    have h : actualSocleArrow (g.comp (algebraMap K K[X])) =
        actualSocleArrow ((u.comp f).comp (algebraMap K K[X])) := by
      rw [arrow_comp, arrow_comp, arrow_comp]
      change actualSocleArrow g ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[X])) = _
      rw [← linePolynomialChart_ground K b, ← Category.assoc, d.coordinate_spec,
        d.over_base, Category.assoc, Category.assoc]
      unfold i
      rw [linePolynomialChart_ground]
    exact RingHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective h) z
  have he : d.lift (actualSocleArrow f ≫ i) =
      Spec.algebraMap R R[ε] ≫ actualSocleArrow f ≫ i ↔ g = u.comp f := by
    rw [← d.coordinate_spec, ← Category.assoc]
    constructor
    · intro h
      have e : actualSocleArrow g = actualSocleArrow (u.comp f) := by
        rw [arrow_comp]
        exact (cancel_mono i).mp h
      exact RingHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective e) z
    · intro h
      rw [show d.coordinate i f = u.comp f from h, arrow_comp]
  refine he.trans ?_
  constructor
  · intro h
    change (g X).snd = _
    rw [h]
    rfl
  · intro hz
    apply Polynomial.ringHom_ext' hc
    exact TrivSqZeroExt.ext (d.coordinate_fst i f X) hz

end WP.AlgebraicGeometry.MarkedCurves.ActualLocalPointDisplacement
