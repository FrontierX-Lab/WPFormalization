import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleFieldPointOpen
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! An actual point of a marked étale chart lifts a geometric point over its original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A lift on underlying points of an étale chart gives an actual lift of an
algebraically closed field-valued point to the same literal chart. -/
theorem actualEtale_lift_algebraicallyClosedPoint {X Y : Scheme.{0}}
    (v : X ⟶ Y) [Etale v]
    {K : Type} [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ Y)
    (x : X) (hx : v x = t (IsLocalRing.closedPoint K)) :
    ∃ u : Spec (CommRingCat.of K) ⟶ X, u ≫ v = t ∧ u (IsLocalRing.closedPoint K) = x := by
  let S := Spec (CommRingCat.of K)
  let p := pullback.snd v t
  let : Etale p := inferInstance
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := v) (g := t) x
    (IsLocalRing.closedPoint K) hx
  obtain ⟨L, _, i, _, y, hy, hI⟩ := actualEtaleFieldScheme_fieldOpenAt p z
  let a := Spec.preimage (i ≫ p)
  have hEtale : a.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (Spec.map_preimage (i ≫ p) ▸ hI)
  let : Algebra K L := a.hom.toAlgebra
  let : Algebra.Etale K L := hEtale
  let : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have hFinite : a.hom.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  let e := RingEquiv.ofBijective a.hom (IsAlgClosed.ringHom_bijective_of_isIntegral a.hom hFinite)
  let s : S ⟶ Spec (CommRingCat.of L) := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have hs : s ≫ i ≫ p = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ (i ≫ p) = _
    rw [← Spec.map_preimage (i ≫ p), ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply))
  refine ⟨s ≫ i ≫ pullback.fst v t, ?_, ?_⟩
  · calc
      _ = s ≫ i ≫ (pullback.fst v t ≫ v) := by simp only [Category.assoc]
      _ = (s ≫ i ≫ p) ≫ t := by
        rw [pullback.condition (f := v) (g := t)]
        rfl
      _ = t := by rw [hs, Category.id_comp]
  · change pullback.fst v t (i (s (IsLocalRing.closedPoint K))) = x
    rw [Subsingleton.elim (s (IsLocalRing.closedPoint K)) y, hy, hz]

end WP.AlgebraicGeometry.MarkedCurves
