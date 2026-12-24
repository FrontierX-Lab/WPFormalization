import Papers.WP.Proof.AlgebraicGeometry.ActualGroundStructurePushforward
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorAffineSectionExact
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechSectionExact

/-! The actual ordered Čech short exact sequence of the original normalized conductor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualNodalSingularι q
private abbrev a := pullback.fst (ν (X := X)) (i q)
private abbrev b := pullback.snd (ν (X := X)) (i q)
private abbrev w := actualNodalNormalizedConductorMap q

private abbrev nRestrict := actualGroundStructurePushforwardUnit q (ν (X := X))
private abbrev dRestrict := actualGroundStructurePushforwardUnit q (i q)
private abbrev wFromN := actualGroundStructurePushforwardMap q (ν (X := X)) (w q) (a q) rfl
private abbrev wFromD :=
  actualGroundStructurePushforwardMap q (i q) (w q) (b q) pullback.condition.symm

private theorem sectionExact {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hNodal : AtWorstNodal q) :
    ActualOrderedCechSectionwiseExact (nRestrict q) (dRestrict q) (wFromN q) (wFromD q) := by
  intro V hV
  let pair (x : Γ(X, V)) :=
    ((nRestrict q).hom.app (op V) x, (dRestrict q).hom.app (op V) x)
  let difference (x : (actualGroundStructurePushforward q (ν (X := X))).obj.obj (op V) ×
      (actualGroundStructurePushforward q (i q)).obj.obj (op V)) :=
    (wFromN q).hom.app (op V) x.1 - (wFromD q).hom.app (op V) x.2
  have hPair : pair = ⇑(actualNodalConductorAffineSectionPair q V) := by
    funext x
    exact Prod.ext (actualGroundStructurePushforwardUnit_app q _ V x)
      (actualGroundStructurePushforwardUnit_app q _ V x)
  have hDiff : difference = ⇑(actualNodalConductorAffineSectionDifference q V) := by
    funext x
    exact congrArg₂ (· - ·)
      (actualGroundStructurePushforwardMap_app q (ν (X := X)) (w q) (a q) rfl V x.1)
      (actualGroundStructurePushforwardMap_app q (i q) (w q) (b q) pullback.condition.symm V x.2)
  change Function.Injective pair ∧ Function.Exact pair difference ∧ Function.Surjective difference
  rw [hPair, hDiff]
  exact actualNodalConductorAffineSection_shortExact q V e hNodal hV

variable [X.IsSeparated] {n m : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (hNodal : AtWorstNodal q) (U : Fin m → X.Opens) (hAffine : ∀ j, IsAffineOpen (U j))

/-- The genuine normalization, singular locus and branch conductor give
the original ordered Čech short complex with its degreewise structural maps. -/
def actualNodalConductorOrderedCechShortComplex : ShortComplex (CochainComplex (ModuleCat K) ℕ) :=
  actualOrderedCechAffineShortComplex U (nRestrict q) (dRestrict q) (wFromN q) (wFromD q)
    (sectionExact q e hNodal) hAffine

theorem actualNodalConductorOrderedCech_shortExact :
    (actualNodalConductorOrderedCechShortComplex q e hNodal U hAffine).ShortExact :=
  actualOrderedCechAffineShortComplex_shortExact U (nRestrict q) (dRestrict q) (wFromN q) (wFromD q)
    (sectionExact q e hNodal) hAffine

end WP.AlgebraicGeometry.MarkedCurves
