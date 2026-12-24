import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedTensorEtale
import Papers.WP.Proof.AlgebraicGeometry.AffineMarkTensorAugmentationKernel
import Papers.WP.Proof.AlgebraicGeometry.RelativeMarkedCommonEtaleIdeal
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdealDual
import Mathlib.RingTheory.RingHom.Etale

/-! The genuine common flat affine chart retaining both original nodal ideals and the actual base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000

open Algebra TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance commonNodalAffineOriginalRing {B : Type} [CommRing B] (u w : B) : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

variable {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Module.Flat R B] [Algebra B C] [IsNoetherianRing C]

/-- The two actual étale charts of the moved mark give one affine chart with
both original ideal extensions, the actual augmentation, and its original ground coefficients. -/
theorem actualCommonNodalAffineMarkedChart_exists
    (ε : A →ₐ[R] R) (u w : B) (q : C →ₐ[B] B)
    (j : B ⊗[R] A →ₐ[B] C) (k : OriginalRing u w →ₐ[B] C)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = baseChangedAugmentation (T := B) ε) (ho : q.comp k = originalMark u w) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra B T) (a : A →+* T)
      (b : OriginalRing u w →ₐ[B] T) (r : T →ₐ[B] B),
      a.Flat ∧ ((algebraMap R B).Etale → a.Etale) ∧ b.toRingHom.Etale ∧
      a.comp (algebraMap R A) = (algebraMap B T).comp (algebraMap R B) ∧
      r.toRingHom.comp a = (algebraMap R B).comp ε.toRingHom ∧
      (RingHom.ker ε.toRingHom).map a = (MarkedNodeIdeal u w).map b.toRingHom ∧
      r.comp b = originalMark u w ∧ RingHom.ker r.toRingHom = (MarkedNodeIdeal u w).map b.toRingHom := by
  let D := B ⊗[R] A
  let M := OriginalRing u w
  let f := (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)).toRingHom
  let p := baseChangedAugmentation (T := B) ε
  have hjE : j.toRingHom.FormallyEtale := by
    let : Algebra D C := j.toRingHom.toAlgebra
    let : Algebra.Etale D C := hj
    show FormallyEtale D C
    infer_instance
  have hkE : k.toRingHom.FormallyEtale := by
    let : Algebra M C := k.toRingHom.toAlgebra
    let : Algebra.Etale M C := hk
    show FormallyEtale M C
    infer_instance
  obtain ⟨d, _, q', c, _, hq', q'', hq'', hLeft, hRight⟩ :=
    relativeMarkedCommonEtaleIdeal p (originalMark u w) q j k hjE hkE hp ho
  let C' := Localization.Away d
  let T := Localization.Away c
  let v := (IsScalarTower.toAlgHom B C' T).comp (IsScalarTower.toAlgHom B C C')
  let a := v.toRingHom.comp (j.toRingHom.comp f)
  let b := v.comp k
  have hvF : v.toRingHom.Flat := by
    have h₁ : (algebraMap C C').Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat C' (Submonoid.powers d))
    have h₂ : (algebraMap C' T).Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.powers c))
    exact h₁.comp h₂
  have hvE : v.toRingHom.Etale := by
    have h₁ : (algebraMap C C').Etale := RingHom.etale_algebraMap.mpr inferInstance
    have h₂ : (algebraMap C' T).Etale := RingHom.etale_algebraMap.mpr inferInstance
    exact RingHom.Etale.stableUnderComposition _ _ h₁ h₂
  have ha : a.Flat := (actualAffineMarkedTensorPullback_flat (R := R) (A := A) (B := B)).comp
    ((RingHom.Etale.iff_flat_and_formallyUnramified.mp hj).1.comp hvF)
  have hb : b.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _ hk hvE
  have hBase : a.comp (algebraMap R A) = (algebraMap B T).comp (algebraMap R B) := by
    apply RingHom.ext
    intro x
    change (v.comp j) ((1 : B) ⊗ₜ[R] algebraMap R A x) = algebraMap B T (algebraMap R B x)
    rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact (v.comp j).commutes (algebraMap R B x)
  have hRead : q''.toRingHom.comp a = (algebraMap R B).comp ε.toRingHom := by
    ext x
    change q'' (algebraMap C' T (algebraMap C C' (j ((1 : B) ⊗ₜ[R] x)))) = algebraMap R B (ε x)
    rw [hq'', hq']
    exact (AlgHom.congr_fun hp ((1 : B) ⊗ₜ[R] x)).trans (by simp [Algebra.smul_def])
  have hRightRead : q''.comp b = originalMark u w := by
    ext x
    change q'' (algebraMap C' T (algebraMap C C' (k x))) = originalMark u w x
    rw [hq'', hq']
    exact DFunLike.congr_fun ho x
  have hIdeal : (RingHom.ker ε.toRingHom).map a = (MarkedNodeIdeal u w).map b.toRingHom := by
    have h₁ : RingHom.ker q''.toRingHom = (RingHom.ker ε.toRingHom).map a := by
      change RingHom.ker q''.toRingHom = (RingHom.ker ε.toRingHom).map (v.toRingHom.comp (j.toRingHom.comp f))
      rw [← RingHom.comp_assoc, ← Ideal.map_map]
      have hpF : (RingHom.ker ε.toRingHom).map f = RingHom.ker p.toRingHom :=
        (affineMarkTensorAugmentation_ker (B := B) ε).symm
      rw [hpF]
      exact hLeft
    exact h₁.symm.trans hRight
  have haE (hRB : (algebraMap R B).Etale) : a.Etale := by
    let : Algebra.Etale R B := RingHom.etale_algebraMap.mp hRB
    have hf : f.Etale := actualAffineMarkedTensorPullback_etale (R := R) (A := A) (B := B)
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ hf hj) hvE
  exact ⟨T, inferInstance, inferInstance, a, b, q'', ha, haE, hb, hBase, hRead, hIdeal, hRightRead, hRight⟩

/-- The two actual étale charts of the moved mark give one affine chart with
both original ideal extensions, the actual augmentation, and its original ground coefficients. -/
theorem actualCommonNodalAffineChart_exists
    (ε : A →ₐ[R] R) (u w : B) (q : C →ₐ[B] B)
    (j : B ⊗[R] A →ₐ[B] C) (k : OriginalRing u w →ₐ[B] C)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = baseChangedAugmentation (T := B) ε) (ho : q.comp k = originalMark u w) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra B T) (a : A →+* T)
      (b : OriginalRing u w →ₐ[B] T) (r : T →ₐ[B] B),
      a.Flat ∧ ((algebraMap R B).Etale → a.Etale) ∧ b.toRingHom.Etale ∧
      a.comp (algebraMap R A) = (algebraMap B T).comp (algebraMap R B) ∧
      r.toRingHom.comp a = (algebraMap R B).comp ε.toRingHom ∧
      (RingHom.ker ε.toRingHom).map a = (MarkedNodeIdeal u w).map b.toRingHom := by
  obtain ⟨T, hT, hBT, a, b, r, ha, haE, hb, hBase, hRead, hIdeal, _, _⟩ :=
    actualCommonNodalAffineMarkedChart_exists ε u w q j k hj hk hp ho
  exact ⟨T, hT, hBT, a, b, r, ha, haE, hb, hBase, hRead, hIdeal⟩

/-- The two actual étale charts of the moved mark give one affine chart with
both original ideal extensions, the actual augmentation, and its original ground coefficients. -/
theorem actualCommonNodalAffineFlatChart_exists
    (ε : A →ₐ[R] R) (u w : B) (q : C →ₐ[B] B)
    (j : B ⊗[R] A →ₐ[B] C) (k : OriginalRing u w →ₐ[B] C)
    (hj : j.toRingHom.Etale) (hk : k.toRingHom.Etale)
    (hp : q.comp j = baseChangedAugmentation (T := B) ε) (ho : q.comp k = originalMark u w) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra B T) (a : A →+* T)
      (b : OriginalRing u w →ₐ[B] T) (r : T →ₐ[B] B),
      a.Flat ∧ b.toRingHom.Etale ∧
      a.comp (algebraMap R A) = (algebraMap B T).comp (algebraMap R B) ∧
      r.toRingHom.comp a = (algebraMap R B).comp ε.toRingHom ∧
      (RingHom.ker ε.toRingHom).map a = (MarkedNodeIdeal u w).map b.toRingHom := by
  obtain ⟨T, hT, hBT, a, b, r, ha, _, hb, hBase, hRead, hIdeal⟩ :=
    actualCommonNodalAffineChart_exists ε u w q j k hj hk hp ho
  exact ⟨T, hT, hBT, a, b, r, ha, hb, hBase, hRead, hIdeal⟩

end WP.AlgebraicGeometry.MarkedCurves
