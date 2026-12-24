import Papers.WP.Proof.Geometry.ActualFourMarkedLogCutCover
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeResidues

/-! The actual three homogeneous residue charts refine each of the nine
original affine charts and still cover the original complete family. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

abbrev OriginalLogarithmicProbeIndex := (Fin 3 × Fin 3) × Fin 3

private abbrev originalLogarithmicProbeRing (a : OriginalLogarithmicProbeIndex) :=
  nativeRing K a.1.2

abbrev originalLogarithmicProbeResidue (a : OriginalLogarithmicProbeIndex) :=
  nativeLogarithmicResidueValues K a.1.1 a.1.2 a.2

private abbrev originalLogarithmicProbeLocalization (a : OriginalLogarithmicProbeIndex) :=
  Localization.Away (originalLogarithmicProbeResidue K a)

abbrev originalLogarithmicProbeRingMap (a : OriginalLogarithmicProbeIndex) :=
  algebraMap (originalLogarithmicProbeRing K a) (originalLogarithmicProbeLocalization K a)

abbrev originalLogarithmicProbeScheme (a : OriginalLogarithmicProbeIndex) :=
  Spec (CommRingCat.of (originalLogarithmicProbeLocalization K a))

theorem originalLogarithmicProbeResidue_unit (a : OriginalLogarithmicProbeIndex) :
    IsUnit (originalLogarithmicProbeRingMap K a (originalLogarithmicProbeResidue K a)) :=
  IsLocalization.map_units _ ⟨originalLogarithmicProbeResidue K a, Submonoid.mem_powers _⟩

abbrev originalLogarithmicProbeChart (a : OriginalLogarithmicProbeIndex) :
    originalLogarithmicProbeScheme K a ⟶ Total K :=
  Spec.map (CommRingCat.ofHom (originalLogarithmicProbeRingMap K a)) ≫
    originalLogCutChart K a.1.1 a.1.2

instance originalLogarithmicProbeChart_open (a : OriginalLogarithmicProbeIndex) :
    IsOpenImmersion (originalLogarithmicProbeChart K a) := by
  unfold originalLogarithmicProbeChart
  infer_instance

def originalLogarithmicProbeAffine (a : OriginalLogarithmicProbeIndex) : (Total K).affineOpens :=
  ⟨originalLogarithmicProbeChart K a ''ᵁ (⊤ : (originalLogarithmicProbeScheme K a).Opens),
    (isAffineOpen_top (originalLogarithmicProbeScheme K a)).image_of_isOpenImmersion
      (originalLogarithmicProbeChart K a)⟩

theorem originalLogarithmicProbeAffine_range (a : OriginalLogarithmicProbeIndex) :
    (originalLogarithmicProbeAffine K a).1 = (originalLogarithmicProbeChart K a).opensRange :=
  (originalLogarithmicProbeChart K a).image_top_eq_opensRange

/-- The original three residue opens over each of the nine native affine
charts cover the same actual total family. -/
theorem originalLogarithmicProbeAffine_cover :
    (⨆ a, (originalLogarithmicProbeAffine K a).1) = ⊤ := by
  apply le_antisymm le_top
  intro x hx
  have hx' : x ∈ ⨆ a, (originalLogCutAffine K a).1 :=
    (originalLogCutAffine_cover K).symm ▸ hx
  obtain ⟨ij, h⟩ := Opens.mem_iSup.mp hx'
  rw [originalLogCutAffine_range] at h
  obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp h
  have hres : (⨆ k, PrimeSpectrum.basicOpen
      (nativeLogarithmicResidueValues K ij.1 ij.2 k)) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (nativeLogarithmicResidueValues_span K ij.1 ij.2)
  have hy' : y ∈ ⨆ k, PrimeSpectrum.basicOpen (nativeLogarithmicResidueValues K ij.1 ij.2 k) :=
    hres.symm ▸ Set.mem_univ y
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hy'
  let a : OriginalLogarithmicProbeIndex := (ij, k)
  change y ∈ PrimeSpectrum.basicOpen (originalLogarithmicProbeResidue K a) at hk
  rw [← Scheme.Hom.opensRange_localizationAway] at hk
  obtain ⟨z, hz⟩ := Scheme.Hom.mem_opensRange.mp hk
  apply Opens.mem_iSup.mpr
  refine ⟨a, ?_⟩
  rw [originalLogarithmicProbeAffine_range]
  apply Scheme.Hom.mem_opensRange.mpr
  refine ⟨z, ?_⟩
  change (Spec.map (CommRingCat.ofHom (originalLogarithmicProbeRingMap K a)) ≫
    originalLogCutChart K ij.1 ij.2) z = x
  rw [Scheme.Hom.comp_apply, hz, hy]

end WP.Geometry.GlobalConormal
