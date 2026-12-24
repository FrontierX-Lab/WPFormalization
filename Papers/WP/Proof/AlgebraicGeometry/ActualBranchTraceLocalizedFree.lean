import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceGeometricCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationFree
import Mathlib.RingTheory.LocalProperties.Projective
/-! Localization of finite free lattices and their common denominators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A)
    [IsLocalization M S]

variable {D B : Type} [CommRing D] [CommRing B]
    [Algebra A D] [Algebra D B] [Algebra A B] [Algebra S B]
    [IsScalarTower A D B] [IsScalarTower A S B]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B]

include M in
theorem lattice_free [Module.Finite A D] [Module.Free A D] :
    Module.Finite S B ∧ Free S B := by
  let f := (IsScalarTower.toAlgHom A D B).toLinearMap
  let _ : IsLocalizedModule M f := isLocalizedModule_iff_isLocalization.mpr inferInstance
  exact ⟨Module.Finite.of_isLocalizedModule M f, Module.free_of_isLocalizedModule M f⟩

variable {E C : Type} [CommRing E] [CommRing C]
    [Algebra A E] [Algebra E C] [Algebra A C] [Algebra S C]
    [IsScalarTower A E C] [IsScalarTower A S C]
    [IsLocalization (Algebra.algebraMapSubmonoid E M) C]
    (i : D →ₐ[A] E) (j : B →ₐ[S] C)
    (he : ∀ d, j (algebraMap D B d) = algebraMap E C (i d))

omit [Algebra A B] [IsScalarTower A D B] [IsScalarTower A S B]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B] in
include M he in
theorem lattice_clear (d : A) (hd : ∀ c, d • c ∈ i.toLinearMap.range) :
    ∀ c, algebraMap A S d • c ∈ j.toLinearMap.range := by
  let f := (IsScalarTower.toAlgHom A E C).toLinearMap
  let _ : IsLocalizedModule M f := isLocalizedModule_iff_isLocalization.mpr inferInstance
  intro c
  obtain ⟨⟨e,s⟩,hs⟩ := IsLocalizedModule.surj M f c
  change s.val • c = f e at hs
  obtain ⟨a,ha⟩ := hd e
  obtain ⟨u,hu⟩ := IsLocalization.map_units S s
  refine ⟨(↑u⁻¹ : S) • algebraMap D B a,?_⟩
  change j _ = _
  rw [map_smul,he]
  change (↑u⁻¹ : S) • f (i.toLinearMap a) = _
  rw [ha,map_smul,← hs]
  rw [← IsScalarTower.algebraMap_smul S d,← IsScalarTower.algebraMap_smul S s.val, ← hu,
    smul_comm (algebraMap A S d),← mul_smul,Units.inv_mul,one_smul]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
