import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange

/-! The stable forgetful functor commutes with reindexing along morphisms of
locally Noetherian complex schemes, including the image point on the contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (h : 2 < 2 * g) (y : T ⟶ S)

private abbrev D := actualForgetOnlyMarkStableFunctor s h
private abbrev B (F : StableMarkedCurveFamily S g 1) := cartesianStableFamily F y
private abbrev C (F : StableMarkedCurveFamily S g 1) :=
  actualForgetOnlyMarkCanonicalAffineGluedComparison s F h

private def cmp (F : StableMarkedCurveFamily S g 1) :
    (D (y ≫ s) h).obj (B y F) ⟶ cartesianStableFamily ((D s h).obj F) y where
  iso := actualForgetOnlyMarkGluedBaseChange s F h y
  hom_over := actualForgetOnlyMarkGluedBaseChange_over s F h y
  marks a := Fin.elim0 a

private theorem contract (F : StableMarkedCurveFamily S g 1) :
    C (y ≫ s) h (B y F) ≫ (cmp s h y F).iso.hom ≫
      pullback.fst ((D s h).obj F).prestable.projection y =
        pullback.fst F.prestable.projection y ≫ C s h F := by
  rw [← Category.assoc, show C (y ≫ s) h (B y F) ≫ (cmp s h y F).iso.hom =
    actualForgetOnlyMarkPulledComparison s F h y from
      actualForgetOnlyMarkGluedBaseChange_comparison s F h y]
  exact pullback.lift_fst _ _ _

private theorem square {F G : StableMarkedCurveFamily S g 1} (a : F ⟶ G) :
    C s h F ≫ ((D s h).map a).iso.hom = a.iso.hom ≫ C s h G :=
  actualForgetOnlyMarkGluedArrow_square s h F G a

set_option maxRecDepth 4900 in
set_option maxHeartbeats 4600000 in
-- The first projection is determined by the original contraction, which is epic.
/-- Pull back and stabilize, or stabilize and pull back. The corresponding
functors on the actual stable family groupoids are naturally isomorphic. -/
def actualForgetOnlyMarkStableBaseChange :
    cartesianStableFamilyFunctor y ⋙ D (y ≫ s) h ≅ D s h ⋙ cartesianStableFamilyFunctor y :=
  NatIso.ofComponents (fun F => (Groupoid.isoEquivHom _ _).symm (cmp s h y F))
    (fun {F G} a => by
      let f : B y F ⟶ B y G := (cartesianStableFamilyFunctor y).map a
      let b := (D s h).map a
      let e := (D (y ≫ s) h).map f
      let k := (cartesianStableFamilyFunctor y).map b
      have hf : f.iso.hom ≫ pullback.fst G.prestable.projection y =
          pullback.fst F.prestable.projection y ≫ a.iso.hom :=
        a.cartesian_hom_fst y F.prestable.section_eq G.prestable.section_eq
      have hk : k.iso.hom ≫ pullback.fst ((D s h).obj G).prestable.projection y =
          pullback.fst ((D s h).obj F).prestable.projection y ≫ b.iso.hom :=
        b.cartesian_hom_fst y ((D s h).obj F).prestable.section_eq
          ((D s h).obj G).prestable.section_eq
      apply MarkedFamilyIso.ext_iso
      apply Iso.ext
      change e.iso.hom ≫ (cmp s h y G).iso.hom = (cmp s h y F).iso.hom ≫ k.iso.hom
      apply pullback.hom_ext
      · let _ : Epi (C (y ≫ s) h (B y F)) :=
          actualForgetOnlyMarkCanonicalAffineGluedComparison_epi (y ≫ s) (B y F) h
        apply (cancel_epi (C (y ≫ s) h (B y F))).mp
        have he : C (y ≫ s) h (B y F) ≫ e.iso.hom = f.iso.hom ≫ C (y ≫ s) h (B y G) :=
          square (y ≫ s) h f
        have hb : C s h F ≫ b.iso.hom = a.iso.hom ≫ C s h G := square s h a
        rw [Category.assoc e.iso.hom, ← Category.assoc, he, Category.assoc, contract,
          ← Category.assoc, hf, Category.assoc (cmp s h y F).iso.hom, hk,
          ← Category.assoc (cmp s h y F).iso.hom, ← Category.assoc (C (y ≫ s) h (B y F)),
          contract, Category.assoc, Category.assoc, hb]
      · have hc : (cmp s h y G).iso.hom ≫ pullback.snd ((D s h).obj G).prestable.projection y =
            ((D (y ≫ s) h).obj (B y G)).prestable.projection := (cmp s h y G).hom_over
        have hd : (cmp s h y F).iso.hom ≫ pullback.snd ((D s h).obj F).prestable.projection y =
            ((D (y ≫ s) h).obj (B y F)).prestable.projection := (cmp s h y F).hom_over
        have h₂ : k.iso.hom ≫ pullback.snd ((D s h).obj G).prestable.projection y =
            pullback.snd ((D s h).obj F).prestable.projection y := k.hom_over
        rw [Category.assoc, hc, Category.assoc (cmp s h y F).iso.hom, h₂, hd]
        exact e.hom_over)

/-- The first projection identifies the two contractions. -/
theorem actualForgetOnlyMarkStableBaseChange_contract (F : StableMarkedCurveFamily S g 1) :
    C (y ≫ s) h (B y F) ≫
        ((actualForgetOnlyMarkStableBaseChange s h y).hom.app F).iso.hom ≫
        pullback.fst ((D s h).obj F).prestable.projection y =
      pullback.fst F.prestable.projection y ≫ C s h F :=
  contract s h y F

/-- The point is the image of the given section, including over a contracted bridge. -/
theorem actualForgetOnlyMarkStableBaseChange_point (F : StableMarkedCurveFamily S g 1) :
    actualForgetOnlyMarkStablePoint (y ≫ s) h (B y F) ≫
        ((actualForgetOnlyMarkStableBaseChange s h y).hom.app F).iso.hom ≫
        pullback.fst ((D s h).obj F).prestable.projection y =
      y ≫ actualForgetOnlyMarkStablePoint s h F := by
  rw [← Category.assoc]
  have he : actualForgetOnlyMarkStablePoint (y ≫ s) h (B y F) ≫
        ((actualForgetOnlyMarkStableBaseChange s h y).hom.app F).iso.hom =
      pullback.lift (y ≫ actualForgetOnlyMarkStablePoint s h F) (𝟙 T)
        (by rw [Category.assoc, actualForgetOnlyMarkStablePoint_section, Category.comp_id,
          Category.id_comp]) := actualForgetOnlyMarkGluedBaseChange_section s F h y
  rw [he, pullback.lift_fst]

end WP.AlgebraicGeometry.MarkedCurves
