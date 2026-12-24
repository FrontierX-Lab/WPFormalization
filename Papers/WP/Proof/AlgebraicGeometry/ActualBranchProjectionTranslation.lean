import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionMarks

/-! Centre the line coordinate at a lifted point, using the entire section when one is present. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S]
    {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of R)} {x : T}

theorem Window.translate (W : Window p x R[X]) (ρ : R →+* S) (hρ : Function.Surjective ρ)
    (v : Spec (CommRingCat.of S) ⟶ T) (hv : v ≫ p = Spec.map (CommRingCat.ofHom ρ))
    (hx : v (closedPoint S) = x) :
    ∃ U : Window p x R[X], Set.range U.inc = Set.range W.inc ∧
      X ∈ U.centre.asIdeal ∧ ∀ z : U.src, U.inc z ∈ Set.range v → X ∈ (U.coord z).asIdeal := by
  have hsubset : Set.range v ⊆ Set.range W.inc := by
    have h₀ : closedPoint S ∈ v ⁻¹ᵁ W.inc.opensRange := ⟨W.point, W.atPoint.trans hx.symm⟩
    have he := (closedPoint_mem_iff _).mp h₀
    rintro _ ⟨s, rfl⟩
    change s ∈ v ⁻¹ᵁ W.inc.opensRange
    rw [he]
    exact Set.mem_univ _
  let w := IsOpenImmersion.lift W.inc v hsubset
  have hw : w ≫ W.inc = v := IsOpenImmersion.lift_fac _ _ _
  let u := Spec.preimage (w ≫ W.coord)
  have hu : Spec.map u = w ≫ W.coord := Spec.map_preimage _
  have hh : CommRingCat.ofHom (algebraMap R R[X]) ≫ u = CommRingCat.ofHom ρ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hu, Category.assoc, ← hv, ← hw, Category.assoc]
    exact congrArg (fun m => w ≫ m) W.base.symm
  obtain ⟨a, ha⟩ := hρ (u.hom X)
  let e := algEquivAevalXAddC (-a)
  let b := Spec.map e.toRingEquiv.toCommRingCatIso.hom
  have : IsIso b := inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))
  have hb : b ≫ Spec.algebraMap R R[X] = Spec.algebraMap R R[X] := by
    unfold b Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  let U : Window p x R[X] := {
    src := W.src
    inc := W.inc
    coord := W.coord ≫ b
    inc_open := inferInstance
    coord_open := inferInstance
    point := W.point
    atPoint := W.atPoint
    base := by rw [Category.assoc, hb, W.base] }
  have hz (z : U.src) (h : U.inc z ∈ Set.range v) : X ∈ (U.coord z).asIdeal := by
    obtain ⟨s, hs⟩ := h
    have he : w s = z := W.inc.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hw]
      exact hs)
    change X ∈ ((W.coord ≫ b) z).asIdeal
    rw [← he, ← Scheme.Hom.comp_apply, ← Category.assoc, ← hu]
    change u.hom (e X) ∈ s.asIdeal
    have hc : u.hom (C a) = ρ a := ConcreteCategory.congr_hom hh a
    rw [algEquivAevalXAddC_apply, aeval_X, map_neg, map_add, map_neg, hc, ha, add_neg_cancel]
    exact s.asIdeal.zero_mem
  exact ⟨U, rfl, hz U.point ⟨closedPoint S, hx.trans U.atPoint.symm⟩, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
