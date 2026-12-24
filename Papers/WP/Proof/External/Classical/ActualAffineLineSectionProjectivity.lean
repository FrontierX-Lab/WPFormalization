import Papers.WP.Proof.External.Classical.ActualIntegralRestrictionSerre
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineFramedPresentation

/-! Framed lines have projective section modules over every affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


theorem spec_line_flat {R : CommRingCat.{0}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] (O : ι → (Spec R).Opens)
    (E : ∀ i, M.over (O i) ≅ SheafOfModules.unit ((Spec R).ringCatSheaf.over (O i)))
    (ho : iSup O = ⊤) : Module.Flat R Γ(M, ⊤) := by
  let S : Set R := {r | ∃ i, PrimeSpectrum.basicOpen r ≤ O i}
  have cover : (⨆ r : S, PrimeSpectrum.basicOpen r.val) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (ho.symm ▸ Opens.mem_top x)
    obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
      Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := R)) hi
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr⟩, hx⟩
  have span := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp cover
  rw [Subtype.range_val] at span
  let B (r : S) : Type := Γ(M, PrimeSpectrum.basicOpen r.val)
  let w (r : S) : Γ(M, ⊤) →ₗ[R] B r :=
    ((modulesSpecToSheaf.obj M).obj.map
      (homOfLE (show (PrimeSpectrum.basicOpen r.val : (Spec R).Opens) ≤ ⊤ from le_top)).op).hom
  have hl : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  let _ (r : S) : IsLocalizedModule.Away r.val (w r) := hl r.val
  apply Module.flat_of_isLocalized_span R _ S span B w
  intro r
  obtain ⟨i, hi⟩ := r.property
  let A := Γ(Spec R, PrimeSpectrum.basicOpen r.val)
  let _ : Module.Flat R A := IsLocalization.flat A (Submonoid.powers r.val)
  let _ : Module.Flat A (B r) := Module.Flat.of_linearEquiv (actualOpenFrameSections (E i) hi)
  exact Module.Flat.trans R A (B r)

theorem affine_line_projective (hf : HasUnitFrames F) (hu : IsAffineOpen U) :
    Module.Projective Γ(W, U) Γ(F, U) := by
  let _ := hf.quasicoherent
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hf.affine_cover
  let _ := actualAffineOpenFramedModule_finitePresentation F O e ho U hu
  let j := hu.fromSpec
  let N := F.restrict j
  let b := ((Scheme.Modules.restrictFunctorIsoPullback j).app F).symm
  let _ : N.IsQuasicoherent := inferInstance
  let _ : Module.Flat Γ(W, U)
      ((moduleSpecΓFunctor (R := Γ(W, U))).obj (F.restrict hu.fromSpec)) := by
    change Module.Flat Γ(W, U) Γ(N, ⊤)
    exact spec_line_flat N (fun i => j ⁻¹ᵁ O i) (actualRankOneFrame_pullback O e j b ho)
      (j.iSup_preimage_eq_top ho)
  let _ := Module.Flat.of_linearEquiv (affineOpenModuleSections F hu).symm
  exact Module.Flat.projective_of_finitePresentation

end GradedSections
end WP.NefFoundations
