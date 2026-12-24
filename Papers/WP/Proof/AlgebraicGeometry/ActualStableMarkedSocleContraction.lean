import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSoclePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionSocleOpen

/-! The infinitesimal point is vertical for the original contraction. At a
field point it is constant on the closure of any fixed open and at every
marked point, and detects nonzero coefficients on their basic opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves.ActualStableMarkedSoclePoint

private abbrev red {B : Type} [CommRing B] (x : B) :=
  actualSocleArrow (Ideal.Quotient.mk (Ideal.span {x}))

private theorem arrow_comp {A C D : Type} [CommRing A] [CommRing C] [CommRing D]
    (u : A →+* C) (v : C →+* D) :
    actualSocleArrow (v.comp u) = actualSocleArrow v ≫ actualSocleArrow u :=
  Spec.map_comp _ _

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
    (a : F ⟶ F) (hr : (cartesianStableFamilyFunctor (red x)).map a = 𝟙 _)

section Local

variable {C : Type} [CommRing C] [_root_.IsReduced C] [IsLocalRing C]
    {w : Spec (CommRingCat.of C) ⟶ F.prestable.curve}
    {q : Spec (CommRingCat.of C[ε]) ⟶ F.prestable.curve}
    (H : ActualStableMarkedSoclePoint x hx hm hk F a w q)

include H hr in
/-- The intrinsic infinitesimal lift is vertical for every contraction of the
family fixed by its original automorphism. -/
theorem contracted {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of B))
    (c : F.prestable.curve ⟶ Y) (hc : c ≫ p = F.prestable.projection)
    (ha : a.iso.hom ≫ c = c) :
    q ≫ c = Spec.algebraMap C C[ε] ≫ w ≫ c := by
  let P := c (w (IsLocalRing.closedPoint C))
  obtain ⟨_, ⟨V, hV, rfl⟩, hPV, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ P) isOpen_univ
  let R := Γ(Y, V)
  let i := hV.fromSpec
  let _ : Algebra B R := (Spec.preimage (i ≫ p)).hom.toAlgebra
  have hip : i ≫ p = Spec.algebraMap B R := (Spec.map_preimage (i ≫ p)).symm
  obtain ⟨A, _, _, _, j, _, L, u, hj, hsub, hu⟩ :=
    actualStableMarked_socle_point_chart x hm hk F a hr w _ (c ⁻¹ᵁ V).isOpen hPV
  have hjc : Set.range (j ≫ c) ⊆ Set.range i := by
    rw [show Set.range i = _ from hV.range_fromSpec]
    rintro _ ⟨t, rfl⟩
    exact hsub ⟨t, rfl⟩
  let k := IsOpenImmersion.lift i (j ≫ c) hjc
  have hki : k ≫ i = j ≫ c := IsOpenImmersion.lift_fac _ _ _
  have hkp : k ≫ Spec.algebraMap B R = Spec.algebraMap B A := by
    rw [← hip, ← Category.assoc, hki, Category.assoc, hc, hj]
  let f := actualAffineOverAlgHom k hkp
  have hf : actualSocleArrow f.toRingHom ≫ i = j ≫ c := by
    rw [show actualSocleArrow f.toRingHom = k from actualAffineOverAlgHom_specMap k hkp]
    exact hki
  have he : q = actualSocleArrow (L.test x hx hm hk u) ≫ j :=
    (actualStableMarked_socle_point_existsUnique x hx hm hk F a hr w).unique H
      ⟨A, inferInstance, inferInstance, inferInstance, j, inferInstance, L, u, hj, hu, rfl⟩
  rw [he, ← hu, Category.assoc, Category.assoc, ← hf, ← Category.assoc,
    ← arrow_comp, L.test_contracted x hx hm hk c ha i f hf u, arrow_comp, arrow_comp,
    Category.assoc, Category.assoc]

include H hr in
/-- A test meeting a nonzero coefficient cannot be the constant lift. -/
theorem nonconstant {A : Type} [CommRing A] [Algebra B A] [Module.Flat B A]
    {j : Spec (CommRingCat.of A) ⟶ F.prestable.curve} [IsOpenImmersion j]
    (hj : j ≫ F.prestable.projection = Spec.algebraMap B A)
    (L : ActualSocleAffineLift x a.iso.hom j) (z t : A)
    (ht : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal B).map (algebraMap B A)) t =
      L.displacement x hx hm hk z)
    (hw : w (IsLocalRing.closedPoint C) ∈
      j '' (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A))) :
    q ≠ Spec.algebraMap C C[ε] ≫ w := by
  obtain ⟨P, hp, he⟩ := hw
  have hs : Set.range w ⊆ Set.range j := by
    rintro _ ⟨b, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint b).map w.continuous).mem_open
      (IsOpenImmersion.isOpen_range j) ⟨P, he⟩
  let k := IsOpenImmersion.lift j w hs
  let u := (Spec.preimage k).hom
  have hu : actualSocleArrow u ≫ j = w := by
    change Spec.map (Spec.preimage k) ≫ j = w
    rw [Spec.map_preimage]
    exact IsOpenImmersion.lift_fac _ _ _
  have eq : actualSocleArrow u (IsLocalRing.closedPoint C) = P := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hu, he]
  have e : actualSocleArrow (L.test x hx hm hk u) ≫ j = q :=
    (actualStableMarked_socle_point_existsUnique x hx hm hk F a hr w).unique
      ⟨A, inferInstance, inferInstance, inferInstance, j, inferInstance, L, u, hj, hu, rfl⟩ H
  intro h
  rw [h, ← hu, ← Category.assoc] at e
  have h' : L.test x hx hm hk u = (algebraMap C C[ε]).comp u := by
    have e' : actualSocleArrow (L.test x hx hm hk u) =
        actualSocleArrow ((algebraMap C C[ε]).comp u) := by
      rw [arrow_comp]
      exact (cancel_mono j).mp e
    exact RingHom.ext fun b => ConcreteCategory.congr_hom (Spec.map_injective e') b
  have hz := (L.test_constant_iff x hx hm hk u).mp h' z t ht
  apply hp
  rw [← eq]
  change u t ∈ IsLocalRing.maximalIdeal C
  rw [hz]
  exact Ideal.zero_mem _

end Local

section Field

variable {K : Type} [Field K] {w : Spec (CommRingCat.of K) ⟶ F.prestable.curve}
    {q : Spec (CommRingCat.of K[ε]) ⟶ F.prestable.curve}
    (H : ActualStableMarkedSoclePoint x hx hm hk F a w q)

include H in
/-- The infinitesimal lift is constant at all marked field points. -/
theorem constant_mark (i : Fin n)
    (hw : w (IsLocalRing.closedPoint K) ∈ Set.range (F.prestable.marks i)) :
    q = Spec.algebraMap K K[ε] ≫ w := by
  obtain ⟨A, _, _, _, j, _, L, u, hj, rfl, rfl⟩ := H
  have h : L.test x hx hm hk u = (algebraMap K K[ε]).comp u := by
    apply (L.test_constant_iff x hx hm hk u).mpr
    intro z t ht
    have he : u t ∈ IsLocalRing.maximalIdeal K :=
      L.mem_prime_of_fixed_section x hx hm hk z t ht F.prestable.projection hj
        (F.prestable.marks i) (F.prestable.section_eq i) (a.marks i)
        (actualSocleArrow u (IsLocalRing.closedPoint K)) hw
    rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at he
  rw [h, arrow_comp, Category.assoc]

include H in
/-- This includes points of attachment to components on which the
automorphism is trivial, not just points inside the fixed open. -/
theorem constant_closure (U : F.prestable.curve.Opens)
    (hU : ∀ {W : Scheme.{0}} (k : W ⟶ F.prestable.curve), (∀ z, k z ∈ U) → k ≫ a.iso.hom = k)
    (hw : w (IsLocalRing.closedPoint K) ∈ closure (U : Set F.prestable.curve)) :
    q = Spec.algebraMap K K[ε] ≫ w := by
  obtain ⟨A, _, _, _, j, _, L, u, _, rfl, rfl⟩ := H
  have h : L.test x hx hm hk u = (algebraMap K K[ε]).comp u := by
    apply (L.test_constant_iff x hx hm hk u).mpr
    intro z t ht
    by_contra h
    let V := PrimeSpectrum.basicOpen t
    have ht' : actualSocleArrow u (IsLocalRing.closedPoint K) ∈ V := by
      change u t ∉ IsLocalRing.maximalIdeal K
      rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    obtain ⟨b, ⟨P, hp, rfl⟩, hb⟩ := (mem_closure_iff.mp hw)
      (j '' (V : Set (PrimeSpectrum A))) (j.isOpenMap _ V.isOpen) ⟨_, ht', rfl⟩
    exact hp (L.mem_prime_of_fixed_open x hx hm hk z t ht U hU P hb)
  rw [h, arrow_comp, Category.assoc]

end Field

end WP.AlgebraicGeometry.MarkedCurves.ActualStableMarkedSoclePoint
