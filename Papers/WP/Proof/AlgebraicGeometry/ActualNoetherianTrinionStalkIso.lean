import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianLocalTrinionMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableFamilyCartesian
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! The marked relative-line theorem applied to the original curve pulled
back to each actual local ring of a Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1
open WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
private abbrev q := F.prestable.projection
private abbrev σ := F.prestable.marks
private abbrev hs := F.prestable.section_eq
private abbrev r (u : PrimeSpectrum R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime u.asIdeal)))

/-- On each actual local affine base scheme of an arbitrary Noetherian
affine base, the literal pullback has the canonical three-marked trivialization. -/
theorem exists_actualTrinion_markedRelativeLineIso_atPrime (u : PrimeSpectrum R) :
    Nonempty (MarkedFamilyIso (pullback.snd (q F) (r u))
      (pullback.snd (toBase K R ρ) (r u)) (cartesianMarks (q F) (r u) (σ F) (hs F))
      (cartesianMarks (toBase K R ρ) (r u) (originalRelativeMark K (basePoint K R ρ))
        (originalRelativeMark_ground K (basePoint K R ρ)))) := by
  let R' := Localization.AtPrime u.asIdeal
  let ρ' := (algebraMap R R').comp ρ
  let G := cartesianRationalStableFamily F (r u)
  obtain ⟨a⟩ := exists_actualTrinion_markedRelativeLineIso_of_noetherian G K ρ'
  let b := originalRelativeMark_baseChange K (basePoint K R ρ) (r u)
  have hBase : r u ≫ basePoint K R ρ = basePoint K R' ρ' := by
    change (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ≫
      Spec.map (CommRingCat.ofHom (ρ.comp Polynomial.C)) =
        Spec.map (CommRingCat.ofHom (ρ'.comp Polynomial.C))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  exact ⟨a.trans (hBase ▸ b).symm⟩

end WP.AlgebraicGeometry.MarkedCurves
