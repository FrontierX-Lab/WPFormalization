import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundGlobalSectionsFlatBaseChange
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-! Actual power sections of a rank-one module along a genuinely flat
affine change of the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
  {X Y : Scheme.{0}} {M : X.Modules} {ι : Type}
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev sourcePower (d : ℕ) := actualZariskiGluedLine O (fun i j => u O F i j ^ d)
private abbrev targetPower (d : ℕ) :=
  actualZariskiGluedLine (fun i => g ⁻¹ᵁ O i)
    (fun i j => actualZariskiGluedLine_restrictTransition O (u O F) g i j ^ d)

private abbrev sourceSections (d : ℕ) :=
  ((affineGroundModuleSheafFunctor q).obj (sourcePower O F d)).obj.obj (op ⊤)
private abbrev targetSections (d : ℕ) :=
  ((affineGroundModuleSheafFunctor p).obj (targetPower (g := g) O F d)).obj.obj (op ⊤)

/-- Flat affine extension on the genuine base commutes with actual
global sections of every true powered line on its inverse image atlas. -/
def actualRankOnePowerFlatSectionEquiv [Module.Flat R K] [QuasiCompact q] [IsSeparated q]
    (cover : iSup O = ⊤) (d : ℕ) :
    (K ⊗[R] sourceSections (q := q) O F d) ≃ₗ[K] targetSections (p := p) (g := g) O F d := by
  letI : (sourcePower O F d).IsLocallyFree := actualZariskiLinePower_locallyFree O F cover d
  let e := actualZariskiLinePower_pullbackIso O F g cover d
  exact actualGroundPullbackTopSectionsTensorEquiv_of_flat H (sourcePower O F d)
    (targetPower (g := g) O F d) e.hom

/-- On a pure tensor the actual flat comparison is the original
coefficientwise pullback followed by multiplication by the new scalar. -/
theorem actualRankOnePowerFlatSectionEquiv_tmul [Module.Flat R K] [QuasiCompact q] [IsSeparated q]
    (cover : iSup O = ⊤) (d : ℕ) (b : K) (a : sourceSections (q := q) O F d) :
    actualRankOnePowerFlatSectionEquiv H O F cover d (b ⊗ₜ[R] a) =
      b • (show targetSections (p := p) (g := g) O F d from
        actualZariskiLinePowerSections_pullback O (u O F) g d a) := by
  let e := actualZariskiLinePower_pullbackIso O F g cover d
  change actualGroundPullbackSectionTensor q p g H.w (sourcePower O F d)
    (targetPower (g := g) O F d) e.hom ⊤ (b ⊗ₜ[R] a) = _
  rw [actualGroundPullbackSectionTensor_tmul]
  apply congrArg (b • ·)
  apply Subtype.ext
  funext i
  exact actualZariskiLinePower_pullbackIso_adjoint_coefficient O F g cover d a i

/-- The actual flat comparison on all powers at once respects their
genuine direct-sum decomposition over the original affine base. -/
def actualRankOneSectionSumFlatEquiv [Module.Flat R K] [QuasiCompact q] [IsSeparated q]
    (cover : iSup O = ⊤) :
    (K ⊗[R] ⨁ d : ℕ, sourceSections (q := q) O F d) ≃ₗ[K]
      ⨁ d : ℕ, targetSections (p := p) (g := g) O F d :=
  TensorProduct.directSumRight R K K (fun d : ℕ => (sourceSections (q := q) O F d : Type)) ≪≫ₗ
    DirectSum.congrLinearEquiv (actualRankOnePowerFlatSectionEquiv H O F cover)

/-- On each original homogeneous pure tensor, the total linear
comparison is exactly the original power-section comparison. -/
theorem actualRankOneSectionSumFlatEquiv_tmul [Module.Flat R K] [QuasiCompact q] [IsSeparated q]
    (cover : iSup O = ⊤) (d : ℕ) (b : K) (a : sourceSections (q := q) O F d) :
    actualRankOneSectionSumFlatEquiv H O F cover
        (b ⊗ₜ[R] DirectSum.lof R ℕ (fun n => (sourceSections (q := q) O F n : Type)) d a) =
      DirectSum.lof K ℕ (fun n => (targetSections (p := p) (g := g) O F n : Type)) d
        (actualRankOnePowerFlatSectionEquiv H O F cover d (b ⊗ₜ[R] a)) := by
  simp only [actualRankOneSectionSumFlatEquiv, LinearEquiv.trans_apply,
    TensorProduct.directSumRight_tmul_lof, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof,
    LinearEquiv.coe_coe]

end WP.AlgebraicGeometry.MarkedCurves
