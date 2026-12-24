import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFamilyFunctionalAvoidance
import Papers.WP.Proof.Geometry.ActualFiniteOrbitInvariantDiscriminant
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrbitStandardEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualInvariantPrincipalOpenAction
import Papers.WP.Proof.Geometry.ActualLocalizedInvariantNumerator

/-! The actual invariant quotient is finite étale on the separating principal open. -/

noncomputable section

namespace WP.NefFoundations

open AlgebraicGeometry

variable {A B G K : Type} [CommRing A] [CommRing B] [Group G] [Fintype G]
  [Field K] [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G]

abbrev actualOrbitLocalizationMap (d : A) :=
  IsLocalization.Away.map (Localization.Away d) (Localization.Away (algebraMap A B d))
    (algebraMap A B) d

/-- The chosen localization of the original map is free of degree equal to the group order. -/
def actualOrbitLocalizationHasDegree (B G : Type) [CommRing B] [Algebra A B] [Fintype G]
    (d : A) : Prop :=
  let _ := (actualOrbitLocalizationMap (B := B) d).toAlgebra
  Nonempty (Module.Basis (Fin (Fintype.card G)) (Localization.Away d)
    (Localization.Away (algebraMap A B d)))

/-- A point with separated translates belongs to a principal open of the original invariant
quotient on which the localized morphism is finite, étale, and surjective. -/
theorem exists_separatedOrbitQuotientOpen (hInj : Function.Injective (algebraMap A B))
    (ev : B →+* K) (x : B)
    (hPoint : ∀ ⦃g h : G⦄, g ≠ h → ev (g • x) ≠ ev (h • x)) :
    ∃ d : A, algebraMap A B d = orbitSeparatingDiscriminant (G := G) x ∧
      ev (algebraMap A B d) ≠ 0 ∧
      IsFinite (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))) ∧
      Etale (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))) ∧
      actualOrbitLocalizationHasDegree B G d := by
  obtain ⟨d, hd, hSep⟩ :=
    exists_invariant_orbitDiscriminant_away_unit (A := A) (G := G) x
  have hEv : ev (algebraMap A B d) ≠ 0 := by
    rw [hd]
    exact orbitSeparatingDiscriminant_eval_ne_zero ev x hPoint
  refine ⟨d, hd, hEv, ?_⟩
  let p := algebraMap A B d
  let T := Localization.Away d
  let L := Localization.Away p
  let f : T →+* L := actualOrbitLocalizationMap d
  let _ : Algebra T L := f.toAlgebra
  have hCompose : f.comp (algebraMap A T) = (algebraMap B L).comp (algebraMap A B) := by
    apply IsLocalization.map_comp
  let _ : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq' hCompose.symm
  let fixed (g : G) : g • p = p := smul_algebraMap g d
  let _ : MulSemiringAction G L := invariantPrincipalOpenAction p fixed
  have act (g : G) (b : B) : algebraMap B L (g • b) = g • algebraMap B L b :=
    (invariantPrincipalOpenAction_algebraMap p fixed g b).symm
  let _ : Algebra.IsInvariant T L G := isInvariant_of_localizationAway d act
  let evalLoc : L →+* K := IsLocalization.Away.lift p (isUnit_iff_ne_zero.mpr hEv)
  let _ : Nontrivial L := evalLoc.domain_nontrivial
  have fixScalar (g : G) (t : T) : g • f t = f t := by
    have hom : (MulSemiringAction.toRingHom G L g).comp f = f := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      ext a
      have hf (a : A) : f (algebraMap A T a) = algebraMap B L (algebraMap A B a) :=
        DFunLike.congr_fun hCompose a
      change g • f (algebraMap A T a) = f (algebraMap A T a)
      rw [hf, ← act, smul_algebraMap]
    exact DFunLike.congr_fun hom t
  let _ : SMulCommClass G T L := ⟨fun g t y => by
    change g • (f t * y) = f t * (g • y)
    rw [MulSemiringAction.smul_mul, fixScalar]⟩
  have hLocInj : Function.Injective f := by
    change Function.Injective (actualOrbitLocalizationMap (B := B) d)
    apply (IsLocalization.Away.map_injective_iff L (algebraMap A B) d).mpr
    intro a ha
    exact ⟨0, by simp [hInj (ha.trans (map_zero (algebraMap A B)).symm)]⟩
  have hUnit (g : G) (hg : g ≠ 1) :
      IsUnit (algebraMap B L x - g • algebraMap B L x) := by
    rw [← act, ← map_sub]
    simpa only [one_smul] using hSep (Ne.symm hg)
  obtain ⟨hFin, hEtale, hSurj⟩ :=
    separating_orbit_SpecMap_finite_etale_surjective (G := G) hLocInj (algebraMap B L x) hUnit
  exact ⟨hFin, hEtale, hSurj,
    exists_basis_of_unit_separated_orbit (G := G) hLocInj (algebraMap B L x) hUnit⟩

/-- A rational point with trivial stabilizer has a finite étale neighborhood of the expected
degree on the actual quotient. No separating coordinate is required as input. -/
theorem exists_freeOrbitQuotientOpen [Infinite K] [Algebra K B] [SMulCommClass G K B]
    (hInj : Function.Injective (algebraMap A B)) (ev : B →ₐ[K] K)
    (hFree : ∀ g : G, g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b) :
    ∃ d : A, ev (algebraMap A B d) ≠ 0 ∧
      IsFinite (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))) ∧
      Etale (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (actualOrbitLocalizationMap (B := B) d))) ∧
      actualOrbitLocalizationHasDegree B G d := by
  obtain ⟨x, hx⟩ := exists_distinguishing_free_orbit ev hFree
  obtain ⟨d, _, hd⟩ := exists_separatedOrbitQuotientOpen (G := G) hInj ev.toRingHom x
    (fun _ _ hne he => hne (hx he))
  exact ⟨d, hd⟩

end WP.NefFoundations
