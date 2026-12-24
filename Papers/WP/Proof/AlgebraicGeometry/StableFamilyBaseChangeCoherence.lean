import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U : Scheme.{0}} {g n : ℕ}

private def identityCartesianMarkedIso {X : Scheme.{0}} (p : X ⟶ S)
    (s : Fin n → (S ⟶ X)) (hs : ∀ j, s j ≫ p = 𝟙 S) :
    MarkedFamilyIso (pullback.snd p (𝟙 S)) p (cartesianMarks p (𝟙 S) s hs) s where
  iso := asIso (pullback.fst p (𝟙 S))
  hom_over := pullback.condition.trans (Category.comp_id _)
  marks i := (cartesianMarks_fst p (𝟙 S) s hs i).trans (Category.id_comp _)

/-- The identity base change agrees with the original marked family via its
actual first projection. -/
def cartesianStableFamilyIdentity :
    cartesianStableFamilyFunctor (g := g) (n := n) (𝟙 S) ≅
      𝟭 (StableMarkedCurveFamily S g n) :=
  NatIso.ofComponents
    (fun F => (Groupoid.isoEquivHom _ _).symm
      (identityCartesianMarkedIso F.prestable.projection F.prestable.marks F.prestable.section_eq))
    (fun {F G} a => by
      apply MarkedFamilyIso.ext_iso
      apply Iso.ext
      change (a.cartesian (𝟙 S) F.prestable.section_eq G.prestable.section_eq).iso.hom ≫
        pullback.fst G.prestable.projection (𝟙 S) =
        pullback.fst F.prestable.projection (𝟙 S) ≫ a.iso.hom
      exact MarkedFamilyIso.cartesian_hom_fst a (𝟙 S)
        F.prestable.section_eq G.prestable.section_eq)

/-- Iterated base change compares to base change along the actual
composite, naturally in a stable marked family and preserving every mark. -/
def cartesianStableFamilyComposition (f : T ⟶ S) (u : U ⟶ T) :
    cartesianStableFamilyFunctor (g := g) (n := n) f ⋙ cartesianStableFamilyFunctor u ≅
      cartesianStableFamilyFunctor (u ≫ f) :=
  NatIso.ofComponents
    (fun F => (Groupoid.isoEquivHom _ _).symm
      (iteratedCartesianMarkedIso F.prestable.projection f u F.prestable.marks F.prestable.section_eq))
    (fun {F G} a => by
      apply MarkedFamilyIso.ext_iso
      apply Iso.ext
      let p := F.prestable.projection
      let q := G.prestable.projection
      let b := a.cartesian f F.prestable.section_eq G.prestable.section_eq
      let c := b.cartesian u (cartesianMarks_snd p f F.prestable.marks F.prestable.section_eq)
        (cartesianMarks_snd q f G.prestable.marks G.prestable.section_eq)
      let e := a.cartesian (u ≫ f) F.prestable.section_eq G.prestable.section_eq
      change c.iso.hom ≫ (iteratedPullbackIso q f u).hom =
        (iteratedPullbackIso p f u).hom ≫ e.iso.hom
      apply pullback.hom_ext
      · have hc := b.cartesian_hom_fst u
          (cartesianMarks_snd p f F.prestable.marks F.prestable.section_eq)
          (cartesianMarks_snd q f G.prestable.marks G.prestable.section_eq)
        have hb := a.cartesian_hom_fst f F.prestable.section_eq G.prestable.section_eq
        have he := a.cartesian_hom_fst (u ≫ f) F.prestable.section_eq G.prestable.section_eq
        change c.iso.hom ≫ pullback.fst (pullback.snd q f) u =
          pullback.fst (pullback.snd p f) u ≫ b.iso.hom at hc
        change b.iso.hom ≫ pullback.fst q f = pullback.fst p f ≫ a.iso.hom at hb
        change e.iso.hom ≫ pullback.fst q (u ≫ f) = pullback.fst p (u ≫ f) ≫ a.iso.hom at he
        rw [Category.assoc, iteratedPullbackIso_fst, ← Category.assoc, hc,
          Category.assoc, hb, Category.assoc, he, iteratedPullbackIso_fst_assoc]
      · rw [Category.assoc, iteratedPullbackIso_snd, c.hom_over,
          Category.assoc, e.hom_over, iteratedPullbackIso_snd])

end WP.AlgebraicGeometry.MarkedCurves
