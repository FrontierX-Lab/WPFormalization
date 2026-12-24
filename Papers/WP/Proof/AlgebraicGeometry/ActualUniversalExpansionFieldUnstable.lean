import Papers.WP.Proof.AlgebraicGeometry.ActualContractedComponentUnstable
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure

/-! An actual expansion is invertible whenever the expanded geometric fibre
has finite automorphisms after its marking is forgotten. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unmarked {X Y : Scheme.{0}} (p : X ⟶ Y) :=
  MarkedFamilyIso p p (Fin.elim0 : Fin 0 → (Y ⟶ X)) Fin.elim0

private theorem iso_of_equal_projections {X Y S T : Scheme.{0}} (p : Y ⟶ S) (y w : T ⟶ S)
    (he : w = y) (a : X ⟶ pullback p y) (b : X ⟶ pullback p w) [IsIso b]
    (ha : b ≫ pullback.fst p w = a ≫ pullback.fst p y)
    (hb : b ≫ pullback.snd p w = a ≫ pullback.snd p y) : IsIso a := by
  subst w
  rw [← show b = a from pullback.hom_ext ha hb]
  infer_instance

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (t : Spec (CommRingCat.of K) ⟶ F.prestable.curve)
    (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev Q := stableUnpointedUniversalDiagonalProj_toNewPoint F
private abbrev d := actualPullbackUniversalSectionContraction F t
private abbrev m := actualPullbackUniversalOriginalSection F t
private abbrev z := m F t (IsLocalRing.closedPoint K)
private abbrev r := (actualMarkedFamilyOfUniversalSection F t).prestable.projection
private abbrev u := (actualMarkedFamilyOfUniversalSection F s).prestable.projection

set_option maxHeartbeats 3200000 in
-- Use the nodal curves in the two actual fibres over the supplied point of the total curve.
include h in
/-- In the universal fibre itself, the exceptional component contradicts unmarked stability. -/
theorem actualPullbackUniversalSectionContraction_iso_or_unstable :
    IsIso (d F t) ∨ ¬ Finite (unmarked (r F t)) := by
  rcases actualPullbackUniversalSectionContraction_fieldGeometry F t with hi | hl
  · exact Or.inl hi
  right
  obtain ⟨L⟩ := hl
  let A := (stableUnpointedUniversalStableMarkedFamily F).prestable
  let B := (cartesianStableFamily F (p F)).prestable
  let X := (actualMarkedFamilyOfUniversalSection F t).prestable.curve
  let Y := pullback (q F) t
  let v := pullback.snd (q F) t
  let P := A.geometricFibres K t
  let R := B.geometricFibres K t
  let _ : IsProper (r F t) := P.proper
  let _ : IsProper v := R.proper
  let _ : IsReduced X := actualPointedPrestableGeometricFibre_isReduced A t
  let _ : IsReduced Y := actualPointedPrestableGeometricFibre_isReduced B t
  let _ : IsNoetherian X := actualPointedPrestableGeometricFibre_isNoetherian A t
  let _ : IsNoetherian Y := actualPointedPrestableGeometricFibre_isNoetherian B t
  let _ : ConnectedSpace X := actualPointedPrestableGeometricFibre_connectedSpace A t
  let _ : ConnectedSpace Y := actualPointedPrestableGeometricFibre_connectedSpace B t
  let _ : IsClosedImmersion (m F t) :=
    isClosedImmersion_of_comp_eq_id v (m F t) (pullback.lift_snd _ _ _)
  have hRange : Set.range (m F t) = {z F t} :=
    Set.range_eq_singleton fun x => congrArg (m F t) (Subsingleton.elim x _)
  have hz : IsClosed ({z F t} : Set Y) := hRange ▸ (m F t).isClosedEmbedding.isClosed_range
  have hFibre : d F t ⁻¹' ({z F t} : Set Y) ∈ irreducibleComponents X := by
    have he := (L.component (actualPullbackUniversalSectionContraction_mark F t)).symm.trans
      L.range_eq
    exact he ▸ irreducibleComponent_mem_irreducibleComponents _
  have hOpen : IsIso (d F t ∣_ (⟨{z F t}ᶜ, hz.isOpen_compl⟩ : Y.Opens)) := by
    have he : (⟨{z F t}ᶜ, hz.isOpen_compl⟩ : Y.Opens) =
        pullback.fst (q F) t ⁻¹ᵁ markingSupportComplement (pullback.diagonal (p F)).ker := by
      ext x
      change x ∉ ({z F t} : Set Y) ↔
        pullback.fst (q F) t x ∉ ((pullback.diagonal (p F)).ker.support : Set _)
      rw [← hRange, actualPullbackUniversalOriginalSection_mem_support_iff F t]
    rw [he]
    exact actualPullbackUniversalSectionContraction_off_mark_isIso F t
  exact actualContractedComponent_not_finite_unmarked (r F t) v P.nodal R.nodal
    P.dimension.le R.dimension.le (d F t) (actualPullbackUniversalSectionContraction_snd F t)
    (z F t) hz hFibre hOpen h P.genus R.genus

set_option maxHeartbeats 3400000 in
-- Both projections of the comparison are needed because the two base maps agree propositionally.
include h in
/-- The actual base change of the expansion is an isomorphism or the unmarked
geometric fibre of its source has infinitely many automorphisms. -/
theorem actualUniversalExpansionBaseChange_iso_or_unstable :
    IsIso (actualUniversalExpansionBaseChange F s hs y) ∨
      ¬ Finite (unmarked (cartesianStableFamily (actualMarkedFamilyOfUniversalSection F s)
        y).prestable.projection) := by
  let e := iteratedPullbackIso (Q F) s y
  rcases actualPullbackUniversalSectionContraction_iso_or_unstable F h (y ≫ s) with hi | hn
  · left
    let b := e.hom ≫ actualUniversalSectionContraction F (y ≫ s)
    let _ : IsIso b := by unfold b actualUniversalSectionContraction; infer_instance
    apply iso_of_equal_projections (p F) y ((y ≫ s) ≫ p F)
      (by rw [Category.assoc, show s ≫ p F = 𝟙 S from hs, Category.comp_id]) _ b
    · rw [actualUniversalExpansionBaseChange, pullback.lift_fst]
      unfold b e actualUniversalExpansionToOriginal actualUniversalSectionContraction
      simp only [Category.assoc, iteratedPullbackIso_fst,
        actualPullbackUniversalSectionContraction_fst_assoc, iteratedPullbackIso_fst_assoc]
      rfl
    · rw [actualUniversalExpansionBaseChange, pullback.lift_snd]
      unfold b e actualUniversalSectionContraction
      rw [Category.assoc, Category.assoc, iteratedPullbackIso_snd,
        actualPullbackUniversalSectionContraction_snd]
      exact iteratedPullbackIso_snd (Q F) s y
  · right
    intro hv
    let a := pullback.snd (u F s) y
    let _ : Finite (MarkedFamilyIso a a (Fin.elim0 : Fin 0 → _) Fin.elim0) := hv
    let M : MarkedFamilyIso a (r F (y ≫ s)) (Fin.elim0 : Fin 0 → _) Fin.elim0 :=
      ⟨e, iteratedPullbackIso_snd (Q F) s y, fun i => Fin.elim0 i⟩
    exact hn (Finite.of_injective M.automorphismEquiv.symm M.automorphismEquiv.symm.injective)

end WP.AlgebraicGeometry.MarkedCurves
