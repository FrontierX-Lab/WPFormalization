import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorAffineSections

/-! The section pullback of the original normalization along two distinct
attachments identifies functions on the retained part by their two residues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [IsReduced X] [IsNoetherian X] [LocallyOfFiniteType q] (U : X.Opens)

private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev square := pullback.condition (f := ν (X := X)) (g := i q)
private abbrev normalized : CommRingCat := Γ(_, (ν (X := X)) ⁻¹ᵁ U)
private abbrev singular : CommRingCat := Γ(_, (i q) ⁻¹ᵁ U)
private abbrev branches : CommRingCat := Γ(_, (a q ≫ ν (X := X)) ⁻¹ᵁ U)
private abbrev restrictBranch :=
  (a q).appLE ((ν (X := X)) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U) le_rfl
private abbrev restrictOrigin := (b q).appLE ((i q) ⁻¹ᵁ U) ((a q ≫ ν (X := X)) ⁻¹ᵁ U)
  (by rw [square q]; exact le_rfl)

variable {B : Type} [CommRing B] [Algebra K B] (f g : B →ₐ[K] K)
    (N : normalized U ≃+* K × B) (D : singular q U ≃+* K × K)
    (E : branches q U ≃+* (K × K) × (K × K))
    (hN : ∀ r, E (restrictBranch q U r) =
      (((N r).1, f (N r).2), ((N r).1, g (N r).2)))
    (hD : ∀ r, E (restrictOrigin q U r) = (((D r).1, (D r).1), ((D r).2, (D r).2)))

private abbrev nr : Γ(X, U) →+* K × B := N.toRingHom.comp ((ν (X := X)).app U).hom
private abbrev dr : Γ(X, U) →+* K × K := D.toRingHom.comp ((i q).app U).hom

omit [Algebra K B] in
private theorem nr_apply (r : Γ(X, U)) : nr U N r = N ((ν (X := X)).app U r) := rfl

omit [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType q] in
private theorem dr_apply (r : Γ(X, U)) : dr q U D r = D ((i q).app U r) := rfl

include hN hD

private theorem branch_residue_eq (h : AtWorstNodal q) (r : Γ(X, U)) :
    (((nr U N r).1, f (nr U N r).2), ((nr U N r).1, g (nr U N r).2)) =
      (((dr q U D r).1, (dr q U D r).1), ((dr q U D r).2, (dr q U D r).2)) := by
  have he : restrictBranch q U ((ν (X := X)).app U r) = restrictOrigin q U ((i q).app U r) :=
    ConcreteCategory.congr_hom (actualNodalNormalizedConductor_sectionPullback q h U).w r
  simpa only [nr_apply, dr_apply, hN, hD] using congrArg E he

set_option maxRecDepth 4100 in
set_option maxHeartbeats 2200000 in
-- Restrict the actual functions to the retained normalization and recover them by the conductor pullback.
/-- For an actual open whose normalized and singular section maps have the two attachment
readouts, restriction identifies its original sections with the two-point pinching algebra. -/
def actualNodalTwoAttachmentSectionPinch (h : AtWorstNodal q) : Γ(X, U) ≃+* f.equalizer g := by
  let equiv := actualNodalNormalizedConductor_sectionPullback q h U
  let P := equiv.map (forget CommRingCat)
  have hLeft (r : Γ(X, U)) : (nr U N r).1 = f (nr U N r).2 := by
    let he := branch_residue_eq q U f g N D E hN hD h r
    exact (congrArg (fun x => x.1.1) he).trans (congrArg (fun x => x.1.2) he).symm
  have hRight (r : Γ(X, U)) : (nr U N r).1 = g (nr U N r).2 := by
    let he := branch_residue_eq q U f g N D E hN hD h r
    exact (congrArg (fun x => x.2.1) he).trans (congrArg (fun x => x.2.2) he).symm
  let c : Γ(X, U) →+* B := (RingHom.snd K B).comp (nr U N)
  let j : Γ(X, U) →+* f.equalizer g := c.codRestrict (f.equalizer g).toSubring (fun r =>
    (hLeft r).symm.trans (hRight r))
  refine RingEquiv.ofBijective j ⟨?_, ?_⟩
  · intro x y hxy
    have he : (nr U N x).2 = (nr U N y).2 := congrArg Subtype.val hxy
    have hs : (nr U N x).1 = (nr U N y).1 := (hLeft x).trans ((congrArg f he).trans (hLeft y).symm)
    apply Types.ext_of_isPullback P
    · exact N.injective (Prod.ext hs he)
    · apply D.injective
      have hx := branch_residue_eq q U f g N D E hN hD h x
      have hy := branch_residue_eq q U f g N D E hN hD h y
      exact Prod.ext ((congrArg (fun z => z.1.1) hx).symm.trans
        (hs.trans (congrArg (fun z => z.1.1) hy)))
        ((congrArg (fun z => z.2.1) hx).symm.trans (hs.trans (congrArg (fun z => z.2.1) hy)))
  · intro c
    let r := N.symm (f c.val, c.val)
    let t := D.symm (f c.val, f c.val)
    have he : restrictBranch q U r = restrictOrigin q U t := by
      apply E.injective
      rw [hN, hD, show N r = _ from N.apply_symm_apply _, show D t = _ from D.apply_symm_apply _]
      exact congrArg (fun k => ((f c.val, f c.val), (f c.val, k))) c.property.symm
    obtain ⟨x, hx, _⟩ := Types.exists_of_isPullback P r t he
    refine ⟨x, Subtype.ext ?_⟩
    change (N ((ν (X := X)).app U x)).2 = c.val
    rw [show (ν (X := X)).app U x = r from hx, show N r = _ from N.apply_symm_apply _]

end WP.AlgebraicGeometry.MarkedCurves
