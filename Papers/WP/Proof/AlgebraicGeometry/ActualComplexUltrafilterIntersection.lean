import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterValuation
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericMapValuationLift

/-! Changing the affine chart of an ultrafilter point on a complex scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

open Filter _root_.Topology

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {I : Type} (l : Ultrafilter I) {X W Y : Scheme.{0}} (p : X ⟶ pt ℂ)

local notation "V" => (finite l : Type)
local notation "F" => FieldOf l

theorem represent_intersection [LocallyOfFiniteType p] (j : W ⟶ X) [IsOpenImmersion j]
    (u : Y ⟶ X) [IsOpenImmersion u] (x : pt F ⟶ W) (y : pt F ⟶ Y)
    (h : x ≫ j = y ≫ u) (hx : x ≫ j ≫ p = Spec.algebraMap ℂ F) :
    ∃ (b : I → Rational (j ≫ p)) (c : I → Rational (u ≫ p)),
      sample l (fun i => (b i).val) = read x ∧ sample l (fun i => (c i).val) = read y ∧
      ∀ i, (b i).val ≫ j = (c i).val ≫ u := by
  let z := pullback.lift x y h
  obtain ⟨A,hA,hz,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := z (IsLocalRing.closedPoint F)) trivial
  have ha : Set.range z ⊆ Set.range hA.fromSpec := by
    rw [hA.range_fromSpec]
    rintro _ ⟨v,rfl⟩
    rw [Subsingleton.elim v (IsLocalRing.closedPoint F)]
    exact hz
  let v := IsOpenImmersion.lift hA.fromSpec z ha
  let a := hA.fromSpec ≫ pullback.fst j u
  let b := hA.fromSpec ≫ pullback.snd j u
  have hv₁ : v ≫ a = x := by
    rw [show a = _ from rfl,← Category.assoc,IsOpenImmersion.lift_fac,pullback.lift_fst]
  have hv₂ : v ≫ b = y := by
    rw [show b = _ from rfl,← Category.assoc,IsOpenImmersion.lift_fac,pullback.lift_snd]
  have he : a ≫ j = b ≫ u := by
    rw [show a = _ from rfl,show b = _ from rfl,Category.assoc,Category.assoc,pullback.condition]
  obtain ⟨w,hw⟩ := represent l (a ≫ j ≫ p) v (by rw [← Category.assoc,hv₁,hx])
  refine ⟨fun i => ⟨(w i).val ≫ a,(Category.assoc _ _ _).trans (w i).property⟩,
    fun i => ⟨(w i).val ≫ b,by
      rw [Category.assoc,← Category.assoc b,← he,Category.assoc a]
      exact (w i).property⟩,?_,?_,?_⟩
  · change sample l (fun i => (w i).val ≫ a) = _
    rw [sample_comp,hw,← read_comp,hv₁]
  · change sample l (fun i => (w i).val ≫ b) = _
    rw [sample_comp,hw,← read_comp,hv₂]
  intro i
  change ((w i).val ≫ a) ≫ j = ((w i).val ≫ b) ≫ u
  rw [Category.assoc,Category.assoc (w i).val b,he]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
