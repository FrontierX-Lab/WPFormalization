import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMapGenericProjectionCover
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFiniteRelativeLineGenus

/-! The original proper model's arithmetic genus has constructible levels
on a generic neighbourhood from its actual prestable geometric generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A K L : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [IsAlgClosed L] [Algebra.IsAlgebraic K L]

set_option maxHeartbeats 400000 in
-- Keep the base projection in the exact Cartesian comparisons before descending the rank.
include K in
/-- If the original proper family over a noetherian complex domain has a
prestable geometric generic fibre, its original residue genus has
constructible levels on an actual generic open of the original base. -/
theorem exists_actualProperCurveGenericGenus_constructibleOpen {X : Scheme.{0}}
    (b : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ))
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] {g : ℕ}
    (F : PrestableFieldFibre (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A L))) p) g) :
    let η : ↥(Spec (CommRingCat.of A)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A)
    ∃ U : (Spec (CommRingCat.of A)).Opens, η ∈ U ∧
      ∀ n : ℕ, IsConstructible {u : U.toScheme |
        actualFamilyResidueGenus (pullback.snd p U.ι) u = n} := by
  obtain ⟨U, hU, hAffU, T, t, hAffT, hFinT, hSurj, a, hFin, ha⟩ :=
    exists_actualPrestableGenericFibre_finiteRelativeLine_openCover A K L b p F
  let : IsAffine U.toScheme := hAffU
  let : IsAffine T := hAffT
  let : IsFinite t := hFinT
  let : Surjective t := hSurj
  let : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  let : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  let v := t ≫ U.ι
  let pU := pullback.snd p U.ι
  let r := pullback.snd (lineStructureMorphism ℂ) b
  let P := (iteratedPullbackIso p U.ι t).trans (pullbackSymmetry p v)
  let R := (pullbackSymmetry v r).trans (iteratedPullbackIso (lineStructureMorphism ℂ) b v)
  have hP : P.hom ≫ pullback.fst v p = pullback.snd pU t := by
    change ((iteratedPullbackIso p U.ι t).hom ≫ (pullbackSymmetry p v).hom) ≫ _ = _
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst, iteratedPullbackIso_snd]
  have hR : R.hom ≫ pullback.snd (lineStructureMorphism ℂ) (v ≫ b) = pullback.fst v r := by
    change ((pullbackSymmetry v r).hom ≫ (iteratedPullbackIso (lineStructureMorphism ℂ) b v).hom) ≫
      _ = _
    rw [Category.assoc, iteratedPullbackIso_snd, pullbackSymmetry_hom_comp_snd]
  let : IsFinite a := hFin
  let m := P.hom ≫ a ≫ R.hom
  let : IsFinite m := inferInstanceAs (IsFinite (P.hom ≫ a ≫ R.hom))
  have hm : m ≫ pullback.snd (lineStructureMorphism ℂ) (v ≫ b) = pullback.snd pU t := by
    change (P.hom ≫ a ≫ R.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, hR, ha, hP]
  let : IsProper pU := inferInstanceAs (IsProper (pullback.snd p U.ι))
  refine ⟨U, hU, fun n ↦ isConstructible_actualFamilyResidueGenus_eq_of_cover pU t n ?_⟩
  rw [← hm]
  exact isConstructible_actualAffineFiniteRelativeLineGenus (v ≫ b) m n

end WP.AlgebraicGeometry.MarkedCurves
