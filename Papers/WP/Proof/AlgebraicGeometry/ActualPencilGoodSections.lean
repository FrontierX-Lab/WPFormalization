import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSmoothMarksOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageDisjointSections
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! The restriction to smooth pairwise distinct marks commutes with base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

open WP.Geometry.Prestable
variable {T : Scheme.{0}} (w : Fin n → (S ⟶ X)) (hw : ∀ i, w i ≫ p = 𝟙 _)
    [IsProper p] [LocallyOfFinitePresentation p] (b : T ⟶ S)
    (hb : ∀ x : T, b x ∈ actualSmoothDisjointMarksOpen p w hw)

include hb in
theorem scalar_disjoint :
    Pairwise fun i j => Disjoint (Set.range (actualScalarSection b p (w i) (hw i)))
      (Set.range (actualScalarSection b p (w j) (hw j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have he : y = x := by
    have e := congrArg (pullback.fst b p) hy
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, actualScalarSection_fst,
      actualScalarSection_fst] at e
    exact e
  subst y
  exact ((mem_actualSmoothDisjointMarksOpen p w hw (b x)).mp (hb x)).2 j i
    (Ne.symm hij) ((actualScalarSection_apply_eq_iff b p _ _ _ _ x).mp hy)

def scalar_smooth (hb : ∀ x : T, b x ∈ actualSmoothDisjointMarksOpen p w hw) (i : Fin n) :
    SmoothSectionNeighbourhood (pullback.fst b p) (actualScalarSection b p (w i) (hw i)) := by
  let U := p.smoothLocus
  have ht : Set.range (b ≫ w i) ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_, ((mem_actualSmoothDisjointMarksOpen p w hw _).mp (hb x)).1 i⟩,rfl⟩
  let v := IsOpenImmersion.lift U.ι (b ≫ w i) ht
  let j := pullback.fst (pullback.snd b p) U.ι
  have h := (IsPullback.of_hasPullback (pullback.snd b p) U.ι).flip.paste_vert
    (IsPullback.of_hasPullback b p).flip
  let k := pullback.lift (actualScalarSection b p (w i) (hw i)) v
    ((actualScalarSection_snd _ _ _ _).trans (IsOpenImmersion.lift_fac U.ι _ ht).symm)
  exact {
    U := pullback (pullback.snd b p) U.ι
    j := j
    open_j := inferInstance
    sectionLift := k
    factor := pullback.lift_fst _ _ _
    smooth := MorphismProperty.of_isPullback (P := @Smooth) h
      (smoothLocus_openRestriction_smooth p) }


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
