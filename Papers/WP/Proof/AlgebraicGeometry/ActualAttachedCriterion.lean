import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGeometricStability
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedGenericPushout
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPushout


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


variable {S : Scheme.{0}} {g d : ℕ}

/-- A reduced closed union is also the pushout along any Cartesian
presentation of its intersection. -/
theorem pushout_of_cover {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [IsReduced Z] [IsClosedImmersion i] [IsClosedImmersion j]
    (hs : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ) :
    IsPushout a b i j := by
  apply (reducedClosedUnion_isPushout i j hc).of_iso hs.isoPullback.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · apply (cancel_epi hs.isoPullback.hom).mp
    simp only [Iso.refl_hom, Iso.symm_hom, Category.comp_id, hs.isoPullback_hom_fst,
      Iso.hom_inv_id_assoc]
  · apply (cancel_epi hs.isoPullback.hom).mp
    simp only [Iso.refl_hom, Iso.symm_hom, Category.comp_id, hs.isoPullback_hom_snd,
      Iso.hom_inv_id_assoc]
  · simp
  simp

/-- The given last sections describe the pushout on every field fibre. -/
theorem fibre_pushout (A : PointedPrestableFamily S g (m + 1))
    (B : PointedPrestableFamily S d (l + 1)) {r : Z ⟶ S} [GeometricallyReduced r]
    (i : A.curve ⟶ Z) (j : B.curve ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = A.projection) (hj : j ≫ r = B.projection)
    (hs : IsPullback (A.marks (Fin.last m)) (B.marks (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ) (y : k ⟶ S) :
    IsPushout (fibreMarks A y (Fin.last m)) (fibreMarks B y (Fin.last l))
      (fibreMap y i hi) (fibreMap y j hj) := by
  obtain ⟨hi',hj',hs',hc'⟩ := fibre_cover A B i j hi hj hs hc y
  let : IsReduced (pullback r y) :=
    GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)
  exact pushout_of_cover hs' hc'

/-- It suffices to construct a pointed prestable closed union over the base.
Stability and the generic-fibre pushout both follow from that construction. -/
theorem Attached.of_cover (V K : Type) [CommRing V] [Field K] [Algebra V K]
    (h : ∀ {m l : ℕ} (A : StableMarkedCurveFamily (Spec (CommRingCat.of V)) 0 (m + 1))
        (B : StableMarkedCurveFamily (Spec (CommRingCat.of V)) 0 (l + 1)),
      ∃ (D : PointedPrestableFamily (Spec (CommRingCat.of V)) 0 (m + l))
        (i : A.prestable.curve ⟶ D.curve) (j : B.prestable.curve ⟶ D.curve),
        IsClosedImmersion i ∧ IsClosedImmersion j ∧ i ≫ D.projection = A.prestable.projection ∧
        j ≫ D.projection = B.prestable.projection ∧
        IsPullback (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last l)) i j ∧
        Set.range i ∪ Set.range j = Set.univ ∧
        D.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
          (fun t => B.prestable.marks t.castSucc ≫ j)) : Attached V K := by
  intro m l A B
  obtain ⟨D,i,j,hi',hj',hi,hj,hs,hc,hm⟩ := h A B
  have hd := stable_glue A B D i j hi hj hm
    (fun _ _ _ y => fibre_cover A.prestable B.prestable i j hi hj hs hc y)
  let : GeometricallyReduced D.projection := D.reduced
  exact ⟨⟨D,hd⟩,i,j,hi,hj,hm,fibre_pushout A.prestable B.prestable i j hi hj hs hc
    (Spec.algebraMap V K)⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
