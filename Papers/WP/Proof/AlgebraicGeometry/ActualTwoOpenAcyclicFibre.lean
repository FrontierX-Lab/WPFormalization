import Papers.WP.Proof.AlgebraicGeometry.ActualOpenDifferenceScalarChange

/-! Vanishing of native first cohomology for a pair of open charts over an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {R M : Type} [CommRing R] [CommRing M]

def Acyclic (Z : Scheme.{0}) : Prop :=
  letI := structureHasExt Z
  Subsingleton ((structureAb Z).H 1)

abbrev FibreAcyclic {S : Scheme.{0}} (q : X ⟶ S) : Prop := geometrically Acyclic q

theorem affine_acyclic [IsAffine X] (q : X ⟶ Spec (CommRingCat.of R)) : FibreAcyclic q := by
  intro L _ y Z f g e
  let := IsAffine.of_isIso e.isoPullback.hom
  exact SocleCover.affineH1_zero _

theorem acyclic_of_difference (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (hi : Acyclic U) (hj : Acyclic V)
    (hc : i.opensRange ⊔ j.opensRange = ⊤) (hs : Difference i.opensRange j.opensRange) :
    Acyclic X := by
  let := structureHasExt X
  let F := structureAb X
  let k : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk k (cokernel.π k) (cokernel.condition k)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel k }
  let W : Bool → X.Opens | false => i.opensRange | true => j.opensRange
  have hW : iSup W = ⊤ := by rw [iSup_bool_eq, sup_comm]; exact hc
  apply subsingleton_H1_of_global_surjective S hS
  apply global_surjective_of_two_open_charts (F := F) W hW hs k
      (cokernel.π k) (cokernel.condition k) hS
  intro b
  cases b
  · change Function.Surjective ((cokernel.π k).hom.app (op i.opensRange))
    rw [← Scheme.Hom.image_top_eq_opensRange i]
    exact actualOpenChart_surjective_of_structureH1_zero i hi k
      (cokernel.π k) (cokernel.condition k) hS
  change Function.Surjective ((cokernel.π k).hom.app (op j.opensRange))
  rw [← Scheme.Hom.image_top_eq_opensRange j]
  exact actualOpenChart_surjective_of_structureH1_zero j hj k
      (cokernel.π k) (cokernel.condition k) hS

theorem fibre_acyclic_of_difference (q : X ⟶ Spec (CommRingCat.of R)) (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (hi : FibreAcyclic (i ≫ q)) (hj : FibreAcyclic (j ≫ q))
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j) (ha : IsAffineOpen (i.opensRange ⊓ j.opensRange))
    (hs : Difference i.opensRange j.opensRange) : FibreAcyclic q := by
  intro L _ y Z f g e
  apply acyclic_of_difference (pullback.fst f i) (pullback.fst f j)
    (hi y _ _ ((IsPullback.of_hasPullback f i).flip.paste_vert e))
    (hj y _ _ ((IsPullback.of_hasPullback f j).flip.paste_vert e))
  · rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst]
    exact top_unique fun x _ => hc (f x)
  rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst]
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  let : Algebra R L := φ.hom.toAlgebra
  exact Difference.pull (R := R) (M := L) e ha hs

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
