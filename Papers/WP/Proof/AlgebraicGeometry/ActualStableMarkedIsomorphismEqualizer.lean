import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalReadoutEqualizer
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineScalarTestsOverSpec
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! A closed representative of the original marked diagonal by fixing the universal coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R]

local notation "U" => actualAffineScalarTests R
local notation "S" => Spec (CommRingCat.of R)

/-- The parameter space can be any affine scheme of finite type over the original
base. This allows imposing a closed mark condition before fixing the coordinates. -/
theorem exists_actualAffineReadoutEqualizer (P : Sheaf (Scheme.zariskiTopology.over S) (Type 0))
    (Y : Over S) [IsAffineHom Y.hom] [LocallyOfFiniteType Y.hom]
    (read : (U).op ⋙ P.obj ⟶ (U).op ⋙ yoneda.obj Y) (u : P.obj.obj (op Y))
    (h : ∀ (T : (CommAlgCat R)ᵒᵖ) (x : P.obj.obj (op ((U).obj T))),
      P.obj.map (read.app (op T) x).op u = x) :
    ∃ (Z : Over S) (j : Z ⟶ Y) (E : P.obj.RepresentableBy Z),
      IsClosedImmersion j.left ∧ IsAffineHom Z.hom ∧ LocallyOfFiniteType Z.hom ∧
      (∀ (T : (CommAlgCat R)ᵒᵖ) (f : (U).obj T ⟶ Z),
        read.app (op T) (E.homEquiv f) = f ≫ j) ∧
      (∀ (T : Over S) (f : T ⟶ Z), E.homEquiv f = P.obj.map (f ≫ j).op u) := by
  let r := actualDenseReadout U P read
  let φ : Y ⟶ Y := r.app (op Y) u
  let Z := equalizer φ (𝟙 Y)
  let j : Z ⟶ Y := equalizer.ι φ (𝟙 Y)
  have hr := actualDenseReadout_recover U P read u h
  let E : P.obj.RepresentableBy Z := actualUniversalReadoutEqualizer P.obj r u hr
  let : IsClosedImmersion j.left :=
    inferInstanceAs (IsClosedImmersion (equalizer.ι φ (𝟙 Y)).left)
  have hj : j.left ≫ Y.hom = Z.hom := Over.w j
  refine ⟨Z, j, E, inferInstance, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [← hj]
    infer_instance
  · rw [← hj]
    infer_instance
  · intro T f
    exact (actualDenseReadout_app U P read T (E.homEquiv f)).symm.trans
      (actualUniversalReadoutEqualizer_read P.obj r u hr f)

end WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (C : Type) [CommRing C] [Algebra R C]

private abbrev U := actualAffineScalarTests R
private abbrev P := actualStableMarkedIsomorphismZariskiSheaf F G
private abbrev Y := Over.mk (Spec.algebraMap R C)

variable (read : (U (R := R)).op ⋙ (P F G).obj ⟶ (U (R := R)).op ⋙ yoneda.obj (Y (R := R) C))
    (u : (P F G).obj.obj (op (Y (R := R) C)))
    (h : ∀ (T : (CommAlgCat R)ᵒᵖ) (x : (P F G).obj.obj (op ((U (R := R)).obj T))),
      (P F G).obj.map (read.app (op T) x).op u = x)

include h in
/-- The actual marked isomorphism sheaf is represented by a closed subscheme of the
affine parameter scheme. The projection on scalar tests recovers exactly the given
coordinates, and the represented arrow is the pullback of the original universal arrow. -/
theorem exists_actualStableMarkedIsomorphismEqualizer [Algebra.FiniteType R C] :
    ∃ (Z : Over (Spec (CommRingCat.of R))) (j : Z ⟶ Y (R := R) C)
      (E : (P F G).obj.RepresentableBy Z),
      IsClosedImmersion j.left ∧ IsAffineHom Z.hom ∧ LocallyOfFiniteType Z.hom ∧
      (∀ (T : (CommAlgCat R)ᵒᵖ) (f : (U (R := R)).obj T ⟶ Z),
        read.app (op T) (E.homEquiv f) = f ≫ j) ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (f : T ⟶ Z),
        E.homEquiv f = (P F G).obj.map (f ≫ j).op u) := by
  let : IsAffineHom (Y (R := R) C).hom := inferInstanceAs (IsAffineHom (Spec.algebraMap R C))
  let : LocallyOfFiniteType (Y (R := R) C).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact exists_actualAffineReadoutEqualizer (P F G) (Y (R := R) C) read u h

/-- Marked isomorphisms of the original two families on an arbitrary scalar test. -/
abbrev actualStableMarkedScalarTest (T : Type) [CommRing T] [Algebra R T] :=
  (P F G).obj.obj (op (Over.mk (Spec.algebraMap R T)))

variable {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

private abbrev onSpec (f : A →ₐ[R] B) :
    Over.mk (Spec.algebraMap R B) ⟶ Over.mk (Spec.algebraMap R A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (actualSpecMap_algHom_over f)

/-- The original pullback of a marked arrow on a scalar test. -/
abbrev actualStableMarkedScalarTestMap (f : A →ₐ[R] B) :
    actualStableMarkedScalarTest F G A → actualStableMarkedScalarTest F G B :=
  fun x => (P F G).obj.map (onSpec f).op x

variable (coord : ∀ (T : Type) [CommRing T] [Algebra R T],
    actualStableMarkedScalarTest F G T → (C →ₐ[R] T))
  (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : actualStableMarkedScalarTest F G A),
    coord B (actualStableMarkedScalarTestMap F G f x) = f.comp (coord A x))

/-- The scalar coefficients of an arrow give its point on the same parameter scheme. -/
def actualStableMarkedScalarReadout :
    (U (R := R)).op ⋙ (P F G).obj ⟶ (U (R := R)).op ⋙ yoneda.obj (Y (R := R) C) where
  app T := ↾fun x => onSpec (coord T.unop.unop x)
  naturality T V f := by
    apply ConcreteCategory.hom_ext
    intro x
    let k := f.unop.unop.hom
    change onSpec (coord V.unop.unop (actualStableMarkedScalarTestMap F G k x)) =
      onSpec k ≫ onSpec (coord T.unop.unop x)
    rw [hnat]
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (k.toRingHom.comp (coord T.unop.unop x).toRingHom)) =
      Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (coord T.unop.unop x).toRingHom)
    rw [CommRingCat.ofHom_comp, Spec.map_comp]

include hnat in
/-- Recovering each marked isomorphism from the universal one at its coordinates
represents the full scheme-valued diagonal, including nonflat scalar changes. -/
theorem exists_actualStableMarkedIsomorphismEqualizer_of_coordinates [Algebra.FiniteType R C]
    (arrow : actualStableMarkedScalarTest F G C)
    (recover : ∀ (T : Type) [CommRing T] [Algebra R T] (x : actualStableMarkedScalarTest F G T),
      actualStableMarkedScalarTestMap F G (coord T x) arrow = x) :
    ∃ Z : Over (Spec (CommRingCat.of R)), Nonempty ((P F G).obj.RepresentableBy Z) ∧
      IsAffineHom Z.hom ∧ LocallyOfFiniteType Z.hom := by
  let r := actualStableMarkedScalarReadout F G C coord hnat
  obtain ⟨Z, _, E, _, ha, hf, _⟩ := exists_actualStableMarkedIsomorphismEqualizer
    F G C r arrow (fun T x => recover T.unop x)
  exact ⟨Z, ⟨E⟩, ha, hf⟩

end WP.AlgebraicGeometry.MarkedCurves
