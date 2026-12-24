import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedParameterClosedConditions
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedParameterCartesianMap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismEqualizer

/-! Imposing ordered marks and then fixing the coordinates of the universal arrow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev H := actualStableMarkedIsomorphismZariskiSheaf F G
private abbrev U (R : Type) [CommRing R] := actualAffineScalarTests R
private abbrev p := F.prestable.projection

section Parameters

variable (Y : Over (Spec (CommRingCat.of R)))
    (read : (U R).op ⋙ (H F G).obj ⟶ (U R).op ⋙ yoneda.obj Y)
    (φ : pullback (p F) Y.hom ≅ pullback (p G) Y.hom)
    (hφ : φ.hom ≫ pullback.snd (p G) Y.hom = pullback.snd (p F) Y.hom)
    (hr : ∀ (A : (CommAlgCat R)ᵒᵖ) (x : (H F G).obj.obj (op ((U R).obj A))),
      MarkedParameter.total F G (T := (U R).obj A) x ≫ pullback.fst (p G) ((U R).obj A).hom =
        MarkedParameter.restriction (p F) (T := (U R).obj A) (P := Y) (read.app (op A) x) ≫
          φ.hom ≫ pullback.fst (p G) Y.hom)

include hφ hr in
/-- All parameter points coming from genuine marked arrows factor naturally through the
closed mark locus. Its universal section still has the original projection formula. -/
theorem exists_actualStableMarkedParameterLocus :
    ∃ (Z : Over (Spec (CommRingCat.of R))) (j : Z ⟶ Y)
      (e : (U R).op ⋙ (H F G).obj ⟶ (U R).op ⋙ yoneda.obj Z) (u : (H F G).obj.obj (op Z)),
      IsClosedImmersion j.left ∧
      (∀ (A : (CommAlgCat R)ᵒᵖ) (x : (H F G).obj.obj (op ((U R).obj A))),
        e.app (op A) x ≫ j = read.app (op A) x) ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (f : T ⟶ Z),
        MarkedParameter.total F G (T := T) ((H F G).obj.map f.op u) ≫ pullback.fst (p G) T.hom =
          MarkedParameter.restriction (p F) (f ≫ j) ≫ φ.hom ≫ pullback.fst (p G) Y.hom) := by
  let : IsProper (p G) := G.prestable.proper
  let : IsSeparated (Over.mk (p G)).hom := inferInstanceAs (IsSeparated (p G))
  let α := MarkedParameter.image F G (P := Y) φ hφ
  let β := MarkedParameter.target G Y
  obtain ⟨Z, j, hj, h⟩ := exists_actualMarkedParameterClosedConditions α β
  let : Mono j := Over.mono_of_mono_left j
  have factor (A : (CommAlgCat R)ᵒᵖ) (x : (H F G).obj.obj (op ((U R).obj A))) :
      ∃ k : (U R).obj A ⟶ Z, k ≫ j = read.app (op A) x := by
    let T := (U R).obj A
    let f : T ⟶ Y := read.app (op A) x
    let a : cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom := x
    exact (h T f).mpr ((MarkedParameter.marks_iff F G φ hφ f
      (MarkedParameter.total F G (T := T) x) a.hom_over (hr A x)).mpr a.marks)
  obtain ⟨e, he⟩ := exists_actualReadoutOverSubobject (U R) (H F G).obj j read factor
  have hm := (h Z j).mp ⟨𝟙 Z, Category.id_comp _⟩
  obtain ⟨u, hu⟩ := MarkedParameter.exists_markedRestriction F G φ hφ j hm
  exact ⟨Z, j, e, u, hj, he,
    fun _ f => MarkedParameter.restriction_on_tests F G φ j f u hu⟩

include hφ hr in
/-- The second equalizer fixes the parameter coordinates, removing scalar ambiguity.
Both closed embeddings are over the given base. -/
theorem exists_actualStableMarkedDiagonal_of_unmarkedParameter
    [IsAffineHom Y.hom] [LocallyOfFiniteType Y.hom] :
    ∃ (W : Over (Spec (CommRingCat.of R))) (i : W ⟶ Y) (E : (H F G).obj.RepresentableBy W),
      IsClosedImmersion i.left ∧ IsAffineHom W.hom ∧ LocallyOfFiniteType W.hom ∧
      ∀ (A : (CommAlgCat R)ᵒᵖ) (f : (U R).obj A ⟶ W),
        read.app (op A) (E.homEquiv f) = f ≫ i := by
  obtain ⟨Z, j, e, u, hj, he, hu⟩ :=
    exists_actualStableMarkedParameterLocus F G Y read φ hφ hr
  have hj' : j.left ≫ Y.hom = Z.hom := Over.w j
  let : IsAffineHom Z.hom := by rw [← hj']; infer_instance
  let : LocallyOfFiniteType Z.hom := by rw [← hj']; infer_instance
  have recover (A : (CommAlgCat R)ᵒᵖ) (x : (H F G).obj.obj (op ((U R).obj A))) :
      (H F G).obj.map (e.app (op A) x).op u = x := by
    apply MarkedParameter.ext F G (T := (U R).obj A)
    have hx := hu ((U R).obj A) (e.app (op A) x)
    rw [he] at hx
    exact hx.trans (hr A x).symm
  obtain ⟨W, k, E, hk, ha, ht, hE, _⟩ := exists_actualAffineReadoutEqualizer (H F G) Z e u recover
  refine ⟨W, k ≫ j, E, ?_, ha, ht, ?_⟩
  · change IsClosedImmersion (k.left ≫ j.left)
    infer_instance
  · intro A f
    exact (he A (E.homEquiv f)).symm.trans
      ((congrArg (fun a => a ≫ j) (hE A f)).trans (Category.assoc _ _ _))

end Parameters

variable (C : Type) [CommRing C] [Algebra R C] [Algebra.FiniteType R C]
    (coord : ∀ (T : Type) [CommRing T] [Algebra R T],
      actualStableMarkedScalarTest F G T → (C →ₐ[R] T))
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f : A →ₐ[R] B) (x : actualStableMarkedScalarTest F G A),
      coord B (actualStableMarkedScalarTestMap F G f x) = f.comp (coord A x))

private abbrev t := Spec.algebraMap R C

include hnat in
/-- A universal unmarked isomorphism that agrees with each actual marked arrow after
the first projection gives the original affine finite-type diagonal, on every test scheme. -/
theorem exists_actualStableMarkedIsomorphism_of_unmarkedCoordinateRecovery
    (φ : pullback (p F) (t (R := R) C) ≅ pullback (p G) (t (R := R) C))
    (hφ : φ.hom ≫ pullback.snd (p G) (t (R := R) C) = pullback.snd (p F) (t (R := R) C))
    (h : ∀ (T : Type) [CommRing T] [Algebra R T] (x : actualStableMarkedScalarTest F G T),
      let l := Spec.algebraMap R T
      let a : cartesianStableFamily F l ⟶ cartesianStableFamily G l := x
      let b := Spec.map (CommRingCat.ofHom (coord T x).toRingHom)
      a.iso.hom ≫ pullback.fst (p G) l = markedCartesianRestriction (p F) (t (R := R) C) b l
        (actualSpecMap_algHom_over (coord T x)) ≫ φ.hom ≫ pullback.fst (p G) (t (R := R) C)) :
    ∃ W : Over (Spec (CommRingCat.of R)), Nonempty ((H F G).obj.RepresentableBy W) ∧
      IsAffineHom W.hom ∧ LocallyOfFiniteType W.hom := by
  let Y := Over.mk (t (R := R) C)
  let : IsAffineHom Y.hom := inferInstanceAs (IsAffineHom (t (R := R) C))
  let : LocallyOfFiniteType Y.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let r := actualStableMarkedScalarReadout F G C coord hnat
  obtain ⟨W, _, E, _, ha, ht, _⟩ := exists_actualStableMarkedDiagonal_of_unmarkedParameter
    F G Y r φ hφ (fun A x => h A.unop x)
  exact ⟨W, ⟨E⟩, ha, ht⟩

end WP.AlgebraicGeometry.MarkedCurves
