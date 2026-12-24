import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFramedModuleFinite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Localization

/-! The actual sections of a framed rank-one quasicoherent module over
an affine open are flat over the original coordinate ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {R : CommRingCat.{0}} (M : (Spec R).Modules) [M.IsQuasicoherent]

/-- The actual affine global section module is flat when its original
unit frames cover the affine scheme. -/
theorem actualAffineFramedModule_flat {ι : Type} (U : ι → (Spec R).Opens)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit ((Spec R).ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) : Module.Flat R Γ(M, ⊤) := by
  let T : Set R := {r | ∃ i, PrimeSpectrum.basicOpen r ≤ U i}
  have hCover : (⨆ r : T, PrimeSpectrum.basicOpen r.val) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x)
    obtain ⟨_, ⟨r, rfl⟩, hx, hr⟩ :=
      Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := R)) hi
    exact Opens.mem_iSup.mpr ⟨⟨r, i, hr⟩, hx⟩
  have hSpan := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hCover
  rw [Subtype.range_val] at hSpan
  let A (r : T) : Type := Γ(Spec R, PrimeSpectrum.basicOpen r.val)
  let B (r : T) : Type := Γ(M, PrimeSpectrum.basicOpen r.val)
  let w (r : T) : Γ(M, ⊤) →ₗ[R] B r :=
    ((modulesSpecToSheaf.obj M).obj.map
      (homOfLE (show (PrimeSpectrum.basicOpen r.val : (Spec R).Opens) ≤ ⊤ from le_top)).op).hom
  have hLocalizing : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  let (r : T) : IsLocalizedModule.Away r.val (w r) := hLocalizing r.val
  refine Module.flat_of_isLocalized_span R Γ(M, ⊤) T hSpan B w fun r => ?_
  obtain ⟨i, hi⟩ := r.property
  let e := actualOpenFrameSections (F i) hi
  let : IsLocalization.Away r.val (A r) := inferInstance
  let : Module.Flat R (A r) := IsLocalization.flat _ (Submonoid.powers r.val)
  exact Module.Flat.of_linearEquiv (e.restrictScalars R)

/-- Flatness of the genuine framed line on any affine open over the
coordinate ring of that open. -/
theorem actualAffineOpenFramedModule_flat {X : Scheme.{0}} (M : X.Modules)
    [M.IsQuasicoherent] {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Flat Γ(X, U) Γ(M, U) := by
  let j := hU.fromSpec
  let N := M.restrict j
  let e : (Scheme.Modules.pullback j).obj M ≅ N :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm
  let V (i : ι) := j ⁻¹ᵁ O i
  let G := actualRankOneFrame_pullback O F j e hO
  have hV : iSup V = ⊤ := by
    change (⨆ i, j ⁻¹ᵁ O i) = ⊤
    rw [← j.preimage_iSup, hO, j.preimage_top]
  let : N.IsQuasicoherent := inferInstance
  let : Module.Flat Γ(X, U)
      ((moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)) := by
    change Module.Flat Γ(X, U) Γ(N, ⊤)
    exact actualAffineFramedModule_flat N V G hV
  let E := MarkedCurves.affineOpenModuleSections M hU
  exact Module.Flat.of_linearEquiv E.symm

/-- A finite, flat morphism makes genuine rank-one source sections flat
over the original target affine chart coordinates. -/
theorem actualFiniteFlatFramedModule_affineSections_flat {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsFinite f] [Flat f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := Module.compHom Γ(M, f ⁻¹ᵁ U) (f.app U).hom
    Module.Flat Γ(Y, U) Γ(M, f ⁻¹ᵁ U) := by
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let S := Γ(M, f ⁻¹ᵁ U)
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Module A S := Module.compHom S (f.app U).hom
  let : IsScalarTower A B S := IsScalarTower.of_compHom A B S
  have hφ : (f.app U).hom.Flat := by
    rw [f.app_eq_appLE]
    exact (HasRingHomProperty.iff_appLE (P := @Flat)).mp ‹Flat f›
      ⟨U, hU⟩ ⟨f ⁻¹ᵁ U, hU.preimage f⟩ le_rfl
  let : Module.Flat A B := hφ
  let : Module.Flat B S := actualAffineOpenFramedModule_flat M O F hO _ (hU.preimage f)
  exact Module.Flat.trans A B S

end WP.AlgebraicGeometry
