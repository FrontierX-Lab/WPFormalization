import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTransitionSquare

/-! The complex comparison coefficient of a chart is exactly the value of
the frame change on the corresponding marked isomorphism of complex curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology WP.Geometry.SectionConormal Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y)

def scalarOf (k : Fin n) : ℂ :=
  complexPointEval (𝟙 ground) (markedCotangentTransition
    (F := (P.family i).family) (G := (P.family j).family)
    (p := (P i).coordinates.point x) (q := (P j).coordinates.point y)
    a k ((P i).frames k) ((P j).frames k)).val

theorem factor_point {w : Point (R i j).W}
    (ha : (P.comparisonOfIso hx hy a).Factors (R i j).span w) (k : Fin n) :
    factor R i j k w = scalarOf a k := by
  let C := (R i j).span
  let D := P.comparisonOfIso hx hy a
  obtain ⟨h₁, h₂, z, hz, hl, hr⟩ := ha
  let p := (P.family i).family.prestable.projection
  let q := (P.family j).family.prestable.projection
  let r := C.rightCart.isoPullback
  let l := C.leftCart.isoPullback
  let v := a.iso.inv ≫ z ≫ r.hom
  have hv : (P.curve j y).prestable.marks k ≫ v =
      w ≫ (cartesianStableFamily (P.family j).family C.right).prestable.marks k := by
    have he : C.marks k ≫ r.hom =
        (cartesianStableFamily (P.family j).family C.right).prestable.marks k := by
      apply pullback.hom_ext
      · rw [Category.assoc, C.rightCart.isoPullback_hom_fst, C.rightMarks]
        exact (cartesianMarks_fst _ _ _ (P.family j).family.prestable.section_eq k).symm
      · rw [Category.assoc, C.rightCart.isoPullback_hom_snd, C.section_eq]
        exact (cartesianMarks_snd _ _ _ (P.family j).family.prestable.section_eq k).symm
    have hm : (P.curve j y).prestable.marks k ≫ a.iso.inv =
        (P.curve i x).prestable.marks k := a.symm.marks k
    have hm' : (P.curve i x).prestable.marks k ≫ z = w ≫ C.marks k :=
      D.factors_marks C w h₁ z hz hl k
    unfold v
    rw [← Category.assoc, hm, ← Category.assoc, hm', Category.assoc, he]
  have hv₁ : v ≫ C.onCartesianFamilies.iso.inv ≫ pullback.fst p C.left =
      a.iso.inv ≫ pullback.fst p ((P i).coordinates.point x) := by
    change (a.iso.inv ≫ z ≫ r.hom) ≫ (r.inv ≫ l.hom) ≫ pullback.fst p C.left = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [C.leftCart.isoPullback_hom_fst]
    exact congrArg (fun u => a.iso.inv ≫ u) hl
  have hv₂ : v ≫ pullback.fst q C.right = pullback.fst q ((P j).coordinates.point y) := by
    change (a.iso.inv ≫ z ≫ r.hom) ≫ pullback.fst q C.right = _
    rw [Category.assoc, Category.assoc, C.rightCart.isoPullback_hom_fst]
    change a.iso.inv ≫ z ≫ (R i j).span.toRight = _
    rw [hr]
    exact a.iso.inv_hom_id_assoc _
  have ht := transition_pull C.onCartesianFamilies a k ((P i).frames k) ((P j).frames k)
    w h₁ h₂ v hv hv₁ hv₂
  have he := congrArg (complexPointEval (𝟙 ground)) ht
  rw [complexPointEval_comap, Category.id_comp] at he
  exact he

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
