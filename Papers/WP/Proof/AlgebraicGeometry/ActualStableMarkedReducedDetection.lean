import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Geometric fibres detect morphisms of actual stable marked families over a reduced base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- For separated targets over a base, geometric points of a reduced source
detect equality of arrows. We test morphisms from fields, including residue maps. -/
theorem actualReducedHom_eq_of_geometricPoints {X Y S : Scheme.{0}} [IsReduced X]
    (q : Y ⟶ S) [IsSeparated q] (a b : X ⟶ Y) (he : a ≫ q = b ≫ q)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ X),
      t ≫ a = t ≫ b) : a = b := by
  let i := equalizer.ι a b
  let _ : Surjective i := ⟨by
    intro x
    let k := X.residueField x
    let K := AlgebraicClosure k
    let u := Spec.algebraMap k K
    let t := u ≫ X.fromSpecResidueField x
    let z := IsLocalRing.closedPoint K
    let v := equalizer.lift t (h K t)
    refine ⟨v z, ?_⟩
    change (v ≫ i) z = x
    rw [show v ≫ i = t from equalizer.lift_ι t (h K t)]
    exact X.fromSpecResidueField_apply x (u z)⟩
  exact ext_of_isDominant_of_isSeparated q he i (equalizer.condition a b)

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S] {g n : ℕ}
    {F G : StableMarkedCurveFamily S g n}

/-- Any two arrows of stable marked families over a reduced locally Noetherian
scheme agree as soon as their pullbacks to all geometric points agree. -/
theorem actualStableMarked_eq_of_geometricFibres (a b : F ⟶ G)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = (cartesianStableFamilyFunctor y).map b) :
    a = b := by
  let _ : Flat F.prestable.projection := F.prestable.flat
  let _ : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let _ : IsReduced F.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian F.prestable.projection
  let _ : IsProper G.prestable.projection := G.prestable.proper
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply actualReducedHom_eq_of_geometricPoints G.prestable.projection a.iso.hom b.iso.hom
    (a.hom_over.trans b.hom_over.symm)
  intro K _ _ t
  let y := t ≫ F.prestable.projection
  let u := pullback.lift t (𝟙 _) (Category.id_comp y).symm
  have lift (f : F ⟶ G) :
      u ≫ ((cartesianStableFamilyFunctor y).map f).iso.hom ≫
        pullback.fst G.prestable.projection y = t ≫ f.iso.hom := by
    rw [show ((cartesianStableFamilyFunctor y).map f).iso.hom ≫
          pullback.fst G.prestable.projection y =
          pullback.fst F.prestable.projection y ≫ f.iso.hom from
          f.cartesian_hom_fst y F.prestable.section_eq G.prestable.section_eq,
        ← Category.assoc, pullback.lift_fst]
  rw [← lift a, ← lift b, h K y]

/-- In particular, a geometrically trivial marked automorphism over a reduced
base is the identity on the entire original family. -/
theorem actualStableMarked_eq_id_of_geometricFibres (a : F ⟶ F)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = 𝟙 _) : a = 𝟙 F :=
  actualStableMarked_eq_of_geometricFibres a (𝟙 F)
    (fun K _ _ y => (h K y).trans ((cartesianStableFamilyFunctor y).map_id F).symm)

end WP.AlgebraicGeometry.MarkedCurves
