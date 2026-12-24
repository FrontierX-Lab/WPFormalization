import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPointwiseChartDescent
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The original flat source chart after restriction to an actual open base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- Composing with an actual open immersion on the base detects flatness. -/
theorem actualFlat_of_openPostcomp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (v : Y ⟶ Z)
    [IsOpenImmersion v] (h : Flat (f ≫ v)) : Flat f := by
  let : Flat (f ≫ v) := h
  apply Flat.of_stalkMap
  intro x
  let a := (v.stalkMap (f x)).hom
  let b := (f.stalkMap x).hom
  let e := (asIso (v.stalkMap (f x))).commRingCatIsoToRingEquiv
  have ha : e.toRingHom = a := rfl
  have hb : (b.comp a).Flat := by
    have hs := congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f v x)
    change ((f ≫ v).stalkMap x).hom = b.comp a at hs
    rw [← hs]
    exact Flat.stalkMap (f ≫ v) x
  have h : ((b.comp a).comp e.symm.toRingHom).Flat :=
    (RingHom.Flat.of_bijective e.symm.bijective).comp hb
  have he : (b.comp a).comp e.symm.toRingHom = b := by
    apply RingHom.ext
    intro t
    change b (a (e.symm t)) = b t
    exact congrArg b (e.apply_symm_apply t)
  rwa [he] at h

/-- A flat chart through a point above an actual open base restriction provides
an actual flat chart of the restricted morphism through that same point. -/
theorem actualFlatSourceChart_openBaseRestriction
    {X Y V T : Scheme.{0}} (f : X ⟶ Y) (v : V ⟶ Y) [IsOpenImmersion v]
    (j : T ⟶ X) [Flat j] (h : Flat (j ≫ f))
    (x : ↥(pullback f v)) (t : T) (ht : j t = pullback.fst f v x) :
    ∃ (Q : Scheme.{0}) (l : Q ⟶ pullback f v) (q : Q),
      l q = x ∧ Flat l ∧ Flat (l ≫ pullback.snd f v) := by
  let E := pullback f v
  let a := pullback.fst f v
  let P := pullback j a
  let l := pullback.snd j a
  let t₀ := pullback.fst j a
  obtain ⟨q, _, hq⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := a) t x ht
  have hFlat : Flat (l ≫ pullback.snd f v ≫ v) := by
    have hEq : l ≫ pullback.snd f v ≫ v = t₀ ≫ j ≫ f := by
      rw [← pullback.condition, ← Category.assoc, ← pullback.condition, Category.assoc]
    rw [hEq]
    let : Flat (j ≫ f) := h
    exact inferInstanceAs (Flat (t₀ ≫ j ≫ f))
  have hComp : Flat ((l ≫ pullback.snd f v) ≫ v) := by
    rw [Category.assoc]
    exact hFlat
  exact ⟨P, l, q, hq, inferInstance, actualFlat_of_openPostcomp (l ≫ pullback.snd f v) v hComp⟩

end WP.AlgebraicGeometry
