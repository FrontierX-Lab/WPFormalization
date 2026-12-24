import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointLocalMarkedModelIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointShortProjectiveResidueMap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianMarkedShortMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNotCuspOverField

/-! The actual short model of the original stable marked curve over a local Noetherian base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [Algebra ℚ R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private theorem residue_charZero : CharZero (IsLocalRing.ResidueField R) :=
  charZero_of_injective_ringHom
    ((algebraMap R (IsLocalRing.ResidueField R)).comp (algebraMap ℚ R)).injective

/-- Every original stable one-pointed genus-one curve over a Noetherian local rational
algebra is isomorphic over its original base and marking to its actual short projective cubic. -/
theorem exists_actualStableOnePointNoetherian_markedShortModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    ∃ (A B : R) (e : F.prestable.curve ≅ projectiveCurve R A B),
      e.hom ≫ toBase R A B = F.prestable.projection ∧
        F.prestable.marks 0 ≫ e.hom = mark R A B := by
  let : CharZero (IsLocalRing.ResidueField R) := residue_charZero
  obtain ⟨A, B, f, V, hBase, hMark, hV, e, hRestrict⟩ :=
    exists_actualStableOnePointNoetherian_markedShortMorphism F
  let : IsIso f := actualOnePointLocal_markedModel_isIso F A B f hBase hMark V hV e hRestrict
  exact ⟨A, B, asIso f, hBase, hMark⟩

set_option maxHeartbeats 1400000 in
-- A genuine marked isomorphism on the original residue fibre excludes the cuspidal model.
/-- The original short presentation lands in the actual punctured parameter
scheme. Stability of its literal residue fibre excludes the cuspidal coefficient pair. -/
theorem exists_actualStableOnePointNoetherian_puncturedMarkedShortModel
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    ∃ (A B : R) (e : F.prestable.curve ≅ projectiveCurve R A B),
      e.hom ≫ toBase R A B = F.prestable.projection ∧
        F.prestable.marks 0 ≫ e.hom = mark R A B ∧ (IsUnit A ∨ IsUnit B) := by
  classical
  let : CharZero (IsLocalRing.ResidueField R) := residue_charZero
  obtain ⟨A, B, e, hBase, hMark⟩ := exists_actualStableOnePointNoetherian_markedShortModel F
  let k := IsLocalRing.ResidueField R
  let u := Spec.map (CommRingCat.ofHom (algebraMap R k))
  let G := cartesianStableFamily F u
  let A₀ := algebraMap R k A
  let B₀ := algebraMap R k B
  let f₀ := actualOnePointShortProjectiveResidueMap F A B e.hom hBase
  let : IsIso (actualBaseChangedRelativeMap e.hom (toBase R A B) u) :=
    (isPullback_actualBaseChangedRelativeMap e.hom (toBase R A B) u).isIso_fst_of_isIso
      (by infer_instance)
  let : IsIso f₀ := by
    unfold f₀ actualOnePointShortProjectiveResidueMap
    infer_instance
  have hFieldModel : ∃ E : G.prestable.curve ≅ projectiveCurve k A₀ B₀,
      E.hom ≫ toBase k A₀ B₀ = G.prestable.projection ∧
      G.prestable.marks 0 ≫ E.hom = mark k A₀ B₀ :=
    ⟨asIso f₀, actualOnePointShortProjectiveResidueMap_toBase F A B e.hom hBase,
      actualOnePointShortProjectiveResidueMap_mark F A B e.hom hBase hMark⟩
  have hNonzero : A₀ ≠ 0 ∨ B₀ ≠ 0 := by
    by_contra! h
    obtain ⟨hA, hB⟩ := h
    rw [hA, hB] at hFieldModel
    obtain ⟨E, hE, hMarkE⟩ := hFieldModel
    exact actualStableOnePoint_not_markedIso_cuspidal_overField G E hE hMarkE
  refine ⟨A, B, e, hBase, hMark, ?_⟩
  simpa only [A₀, B₀, k, IsLocalRing.ResidueField.algebraMap_eq,
    IsLocalRing.residue_ne_zero_iff_isUnit] using hNonzero

end WP.AlgebraicGeometry.MarkedCurves
