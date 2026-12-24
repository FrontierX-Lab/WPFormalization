import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRationalFamily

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

/-- Pulling a leg back along an arbitrary change of base gives a Cartesian square. -/
theorem fibreMap_pullback (y : T ⟶ S) (i : X ⟶ Z) (hi : i ≫ r = p) :
    IsPullback (fibreMap y i hi) (pullback.fst p y) (pullback.fst r y) i := by
  apply IsPullback.of_right _ (fibreMap_fst y i hi) (IsPullback.of_hasPullback r y).flip
  rw [fibreMap_snd, hi]
  exact (IsPullback.of_hasPullback p y).flip

variable {g d : ℕ}

@[reassoc]
theorem first_projection (A : PointedPrestableFamily S g n) (y : k ⟶ S) (t : Fin n) :
    fibreMarks A y t ≫ pullback.fst A.projection y = y ≫ A.marks t :=
  cartesianMarks_fst A.projection y A.marks A.section_eq t

@[reassoc]
theorem second_projection (A : PointedPrestableFamily S g n) (y : k ⟶ S) (t : Fin n) :
    fibreMarks A y t ≫ pullback.snd A.projection y = 𝟙 _ :=
  cartesianMarks_snd A.projection y A.marks A.section_eq t

theorem fibreMarks_pullback (A : PointedPrestableFamily S g n) (y : k ⟶ S) (t : Fin n) :
    IsPullback (fibreMarks A y t) y (pullback.fst A.projection y) (A.marks t) := by
  apply IsPullback.of_right _ (first_projection A y t)
    (IsPullback.of_hasPullback A.projection y).flip
  rw [second_projection, A.section_eq]
  exact IsPullback.of_horiz_isIso (CommSq.mk (by simp))

theorem fibreMap_mem_range (y : T ⟶ S) (i : X ⟶ Z) (hi : i ≫ r = p)
    (z : ↥(pullback r y)) (hz : pullback.fst r y z ∈ Set.range i) :
    z ∈ Set.range (fibreMap y i hi) := by
  obtain ⟨x,hx⟩ := hz
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback (fibreMap_pullback y i hi)
    z x hx.symm
  exact ⟨w,hw⟩

/-- A closed cover meeting along the last sections retains all three properties
after any field extension, including the scheme-theoretic intersection. -/
theorem fibre_cover (A : PointedPrestableFamily S g (m + 1))
    (B : PointedPrestableFamily S d (l + 1)) {r : Z ⟶ S}
    (i : A.curve ⟶ Z) (j : B.curve ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = A.projection) (hj : j ≫ r = B.projection)
    (hs : IsPullback (A.marks (Fin.last m)) (B.marks (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ) (y : k ⟶ S) :
    IsClosedImmersion (fibreMap y i hi) ∧ IsClosedImmersion (fibreMap y j hj) ∧
    IsPullback (fibreMarks A y (Fin.last m)) (fibreMarks B y (Fin.last l))
      (fibreMap y i hi) (fibreMap y j hj) ∧
    Set.range (fibreMap y i hi) ∪ Set.range (fibreMap y j hj) = Set.univ := by
  refine ⟨MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (fibreMap_pullback y i hi).flip inferInstance,
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (fibreMap_pullback y j hj).flip inferInstance,?_,?_⟩
  · have he : fibreMarks A y (Fin.last m) ≫ fibreMap y i hi =
        fibreMarks B y (Fin.last l) ≫ fibreMap y j hj := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, fibreMap_fst, fibreMap_fst,
          first_projection_assoc, first_projection_assoc, hs.w]
      rw [Category.assoc, Category.assoc, fibreMap_snd, fibreMap_snd,
        second_projection, second_projection]
    apply IsPullback.of_bot _ he (fibreMap_pullback y j hj)
    rw [first_projection, fibreMap_fst]
    exact (fibreMarks_pullback A y _).paste_vert hs
  apply Set.eq_univ_of_forall
  intro z
  exact (hc.symm.le (Set.mem_univ (pullback.fst r y z))).imp
    (fibreMap_mem_range y i hi z) (fibreMap_mem_range y j hj z)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
