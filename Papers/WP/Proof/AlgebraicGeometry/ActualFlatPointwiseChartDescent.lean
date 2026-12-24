import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Flatness detected by the original stalks of pointwise flat source charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000

open AlgebraicGeometry CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

private theorem flat_of_faithfully_flat_tower
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.Flat R T] [Module.FaithfullyFlat S T] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro M N _ _ _ _ f hf
  let b := f.baseChange S
  let b' := b.baseChange T
  let eM := AlgebraTensorModule.cancelBaseChange R S T T M
  let eN := AlgebraTensorModule.cancelBaseChange R S T T N
  have hNat (x : T ⊗[S] (S ⊗[R] M)) : eN (b' x) = f.baseChange T (eM x) := by
    induction x using TensorProduct.inductionOn with
    | tmul t x =>
      induction x using TensorProduct.inductionOn with
      | tmul s m =>
        change eN (b.baseChange T (t ⊗ₜ[S] (s ⊗ₜ[R] m))) =
          f.baseChange T (eM (t ⊗ₜ[S] (s ⊗ₜ[R] m)))
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
          AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul]
      | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy, map_add, map_add]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hT : Function.Injective (f.baseChange T) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hB : Function.Injective b' := by
    intro x y h
    apply eM.injective
    apply hT
    rw [← hNat x, ← hNat y, h]
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective S T b).mp hB

/-- Flatness of the composite descends along a faithfully flat map of source rings. -/
theorem actualRingHomFlat_of_faithfullyFlat_postcomp
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (h : (g.comp f).Flat) (hg : g.FaithfullyFlat) : f.Flat := by
  algebraize [f, g, g.comp f]
  let : Module.FaithfullyFlat S T := hg
  let : Module.Flat R T := h
  exact flat_of_faithfully_flat_tower (R := R) (S := S) (T := T)

/-- A flat source chart through each actual point detects flatness of the
original morphism on its original stalks. -/
theorem actualFlat_of_pointwiseFlatCharts {X Y : Scheme.{0}} (f : X ⟶ Y)
    (h : ∀ x : X, ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Flat j ∧ Flat (j ≫ f)) : Flat f := by
  apply Flat.of_stalkMap
  intro x
  obtain ⟨Z, j, z, hz, hj, hcomp⟩ := h x
  subst x
  let : Flat j := hj
  let : Flat (j ≫ f) := hcomp
  let a := (f.stalkMap (j z)).hom
  let b := (j.stalkMap z).hom
  have hb : b.FaithfullyFlat := by
    let : Algebra (X.presheaf.stalk (j z)) (Z.presheaf.stalk z) := b.toAlgebra
    let : Module.Flat (X.presheaf.stalk (j z)) (Z.presheaf.stalk z) := Flat.stalkMap j z
    let : IsLocalHom (algebraMap (X.presheaf.stalk (j z)) (Z.presheaf.stalk z)) := j.toLRSHom.prop z
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hba : (b.comp a).Flat := by
    have hs := congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp j f z)
    change ((j ≫ f).stalkMap z).hom = b.comp a at hs
    rw [← hs]
    exact Flat.stalkMap (j ≫ f) z
  exact actualRingHomFlat_of_faithfullyFlat_postcomp a b hba hb

end WP.AlgebraicGeometry
