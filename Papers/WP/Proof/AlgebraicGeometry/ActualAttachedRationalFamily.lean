import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalCut

/-! Lifting a marked pushout to a family over the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


variable {S : Scheme.{0}} {p : X ⟶ S} {r : Z ⟶ S}

/-- The arrow between two fibres induced by a morphism over the base. -/
abbrev fibreMap (y : T ⟶ S) (i : X ⟶ Z) (hi : i ≫ r = p) :
    pullback p y ⟶ pullback r y :=
  pullback.map p y r y i (𝟙 _) (𝟙 _) ((Category.comp_id p).trans hi.symm)
    ((Category.comp_id y).trans (Category.id_comp y).symm)

@[reassoc]
theorem fibreMap_fst (y : T ⟶ S) (i : X ⟶ Z) (hi : i ≫ r = p) :
    fibreMap y i hi ≫ pullback.fst r y = pullback.fst p y ≫ i := by
  simp [fibreMap]

@[reassoc]
theorem fibreMap_snd (y : T ⟶ S) (i : X ⟶ Z) (hi : i ≫ r = p) :
    fibreMap y i hi ≫ pullback.snd r y = pullback.snd p y := by
  simp [fibreMap]

@[reassoc]
theorem fibreMarks_first (A : PointedPrestableFamily S 0 n) (y : k ⟶ S) (t : Fin n) :
    fibreMarks A y t ≫ pullback.fst A.projection y = y ≫ A.marks t :=
  cartesianMarks_fst A.projection y A.marks A.section_eq t

@[reassoc]
theorem fibreMarks_second (A : PointedPrestableFamily S 0 n) (y : k ⟶ S) (t : Fin n) :
    fibreMarks A y t ≫ pullback.snd A.projection y = 𝟙 _ :=
  cartesianMarks_snd A.projection y A.marks A.section_eq t

/-- Concatenation along the two last sections commutes with passage to fibres. -/
theorem fibre_marks_add (A : PointedPrestableFamily S 0 (m + 1))
    (B : PointedPrestableFamily S 0 (l + 1)) (D : PointedPrestableFamily S 0 (m + l))
    (i : A.curve ⟶ D.curve) (j : B.curve ⟶ D.curve)
    (hi : i ≫ D.projection = A.projection) (hj : j ≫ D.projection = B.projection)
    (hs : D.marks = Fin.addCases (fun t => A.marks t.castSucc ≫ i)
      (fun t => B.marks t.castSucc ≫ j)) (y : k ⟶ S) :
    fibreMarks D y = Fin.addCases
      (fun t => fibreMarks A y t.castSucc ≫ fibreMap y i hi)
      (fun t => fibreMarks B y t.castSucc ≫ fibreMap y j hj) := by
  funext t
  cases t using Fin.addCases with
  | left t =>
    rw [Fin.addCases_left]
    apply pullback.hom_ext
    · rw [fibreMarks_first, Category.assoc, fibreMap_fst, fibreMarks_first_assoc, hs]
      simp only [Fin.addCases_left]
    rw [fibreMarks_second, Category.assoc, fibreMap_snd, fibreMarks_second]
  | right t =>
    rw [Fin.addCases_right]
    apply pullback.hom_ext
    · rw [fibreMarks_first, Category.assoc, fibreMap_fst, fibreMarks_first_assoc, hs]
      simp only [Fin.addCases_right]
    rw [fibreMarks_second, Category.assoc, fibreMap_snd, fibreMarks_second]

/-- Existence of an attached family with the prescribed markings and a
pushout on the generic fibre. -/
def Attached (V : Type) [CommRing V] (K : Type) [Field K] [Algebra V K] : Prop :=
  ∀ {m l : ℕ} (A : StableMarkedCurveFamily (Spec (CommRingCat.of V)) 0 (m + 1))
    (B : StableMarkedCurveFamily (Spec (CommRingCat.of V)) 0 (l + 1)),
    ∃ (D : StableMarkedCurveFamily (Spec (CommRingCat.of V)) 0 (m + l))
      (i : A.prestable.curve ⟶ D.prestable.curve) (j : B.prestable.curve ⟶ D.prestable.curve)
      (hi : i ≫ D.prestable.projection = A.prestable.projection)
      (hj : j ≫ D.prestable.projection = B.prestable.projection),
      D.prestable.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
        (fun t => B.prestable.marks t.castSucc ≫ j) ∧
      IsPushout (fibreMarks A.prestable (Spec.algebraMap V K) (Fin.last m))
        (fibreMarks B.prestable (Spec.algebraMap V K) (Fin.last l))
        (fibreMap (Spec.algebraMap V K) i hi) (fibreMap (Spec.algebraMap V K) j hj)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
