import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleTest

/-! The infinitesimal point obtained from the actual family does not
depend on an affine chart. Local tests suffice for this descent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Spectrum of a map of coefficient rings of the tests. -/
abbrev actualSocleArrow {A C : Type} [CommRing A] [CommRing C] (u : A →+* C) :=
  Spec.map (CommRingCat.ofHom u)

private theorem arrow_comp {A C D : Type} [CommRing A] [CommRing C] [CommRing D]
    (u : A →+* C) (v : C →+* D) :
    actualSocleArrow (v.comp u) = actualSocleArrow v ≫ actualSocleArrow u :=
  Spec.map_comp _ _

private abbrev red {B : Type} [CommRing B] (x : B) :=
  actualSocleArrow (Ideal.Quotient.mk (Ideal.span {x}))

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
    (a : F ⟶ F) (hr : (cartesianStableFamilyFunctor (red x)).map a = 𝟙 _)
    {C : Type} [CommRing C] [_root_.IsReduced C]
    (w : Spec (CommRingCat.of C) ⟶ F.prestable.curve)

include hm hk hr in
omit [IsArtinianRing B] [_root_.IsReduced C] in
/-- A local test factors through an affine chart of the lifted automorphism
inside any prescribed open neighbourhood of the closed point. -/
theorem actualStableMarked_socle_point_chart [IsLocalRing C] (U : Set F.prestable.curve)
    (ho : IsOpen U) (hu : w (IsLocalRing.closedPoint C) ∈ U) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A) (_ : Module.Flat B A)
      (j : Spec (CommRingCat.of A) ⟶ F.prestable.curve) (_ : IsOpenImmersion j)
      (_ : ActualSocleAffineLift x a.iso.hom j) (u : A →+* C),
        j ≫ F.prestable.projection = Spec.algebraMap B A ∧ Set.range j ⊆ U ∧
        actualSocleArrow u ≫ j = w := by
  let X := F.prestable.curve
  obtain ⟨_, ⟨V, hV, rfl⟩, hPV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hu ho
  let A := Γ(X, V)
  let j := hV.fromSpec
  let p := F.prestable.projection
  let _ : Algebra B A := (Spec.preimage (j ≫ p)).hom.toAlgebra
  have hj : j ≫ p = Spec.algebraMap B A := (Spec.map_preimage (j ≫ p)).symm
  let _ : Flat p := F.prestable.flat
  have hflat : Flat (Spec.algebraMap B A) := by rw [← hj]; infer_instance
  let _ : Module.Flat B A := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat
  obtain ⟨L⟩ := actualStableMarkedSocleChart (A := A) x hm hk F a hr j hj
  have hs : Set.range w ⊆ Set.range j := by
    rw [show Set.range j = _ from hV.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact (IsLocalRing.specializes_closedPoint z).mem_open (w ⁻¹ᵁ V).isOpen hPV
  let i := IsOpenImmersion.lift j w hs
  refine ⟨A, inferInstance, inferInstance, inferInstance, j, inferInstance, L,
    (Spec.preimage i).hom, hj, hV.range_fromSpec ▸ hVU, ?_⟩
  change Spec.map (Spec.preimage i) ≫ j = w
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

/-- A lift read from a coordinate chart of this actual stable family. -/
def ActualStableMarkedSoclePoint (q : Spec (CommRingCat.of C[ε]) ⟶ F.prestable.curve) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra B A) (_ : Module.Flat B A)
    (j : Spec (CommRingCat.of A) ⟶ F.prestable.curve) (_ : IsOpenImmersion j)
    (L : ActualSocleAffineLift x a.iso.hom j) (u : A →+* C),
      j ≫ F.prestable.projection = Spec.algebraMap B A ∧
      actualSocleArrow u ≫ j = w ∧ actualSocleArrow (L.test x hx hm hk u) ≫ j = q

private theorem restrict_point
    {A R : Type} [CommRing A] [CommRing R] [Algebra B A] [Algebra B R]
    [Module.Flat B A] [Module.Flat B R]
    {j : Spec (CommRingCat.of A) ⟶ F.prestable.curve} [IsOpenImmersion j]
    {i : Spec (CommRingCat.of R) ⟶ F.prestable.curve}
    (L : ActualSocleAffineLift x a.iso.hom j) (M : ActualSocleAffineLift x a.iso.hom i)
    (u : A →+* C) (v : R →+* C)
    (hj : j ≫ F.prestable.projection = Spec.algebraMap B A)
    (hi : i ≫ F.prestable.projection = Spec.algebraMap B R)
    (h : Set.range i ⊆ Set.range j) (he : actualSocleArrow u ≫ j = actualSocleArrow v ≫ i) :
    actualSocleArrow (L.test x hx hm hk u) ≫ j =
      actualSocleArrow (M.test x hx hm hk v) ≫ i := by
  let k := IsOpenImmersion.lift j i h
  have hkj : k ≫ j = i := IsOpenImmersion.lift_fac _ _ _
  have hk' : k ≫ Spec.algebraMap B A = Spec.algebraMap B R := by
    rw [← hj, ← Category.assoc, hkj, hi]
  let f := actualAffineOverAlgHom k hk'
  have hf : actualSocleArrow f.toRingHom ≫ j = i := by
    rw [show actualSocleArrow f.toRingHom = k from actualAffineOverAlgHom_specMap k hk']
    exact hkj
  have hu : u = v.comp f.toRingHom := by
    have eq : actualSocleArrow u = actualSocleArrow (v.comp f.toRingHom) := by
      apply (cancel_mono j).mp
      rw [arrow_comp, Category.assoc, hf, he]
    exact RingHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective eq) z
  rw [hu, L.test_restrict x hx hm hk M f hf v, arrow_comp, Category.assoc, hf]

include hr in
/-- A local reduced point has a unique infinitesimal lift prescribed by
the displacement, independently of the chosen affine chart. -/
theorem actualStableMarked_socle_point_existsUnique [IsLocalRing C] :
    ∃! q, ActualStableMarkedSoclePoint x hx hm hk F a w q := by
  obtain ⟨A, _, _, _, j, _, L, u, hj, _, hu⟩ := actualStableMarked_socle_point_chart
    x hm hk F a hr w Set.univ isOpen_univ (Set.mem_univ _)
  refine ⟨_, ⟨A, inferInstance, inferInstance, inferInstance, j, inferInstance, L, u,
    hj, hu, rfl⟩, ?_⟩
  rintro q ⟨A', _, _, _, j', _, L', u', hj', hu', rfl⟩
  let U := Set.range j ∩ Set.range j'
  have ho : IsOpen U := (IsOpenImmersion.isOpen_range j).inter (IsOpenImmersion.isOpen_range j')
  let z := IsLocalRing.closedPoint C
  have hz : w z ∈ U := ⟨⟨actualSocleArrow u z,
    congrArg (fun e : Spec (CommRingCat.of C) ⟶ F.prestable.curve => e z) hu⟩,
    ⟨actualSocleArrow u' z,
    congrArg (fun e : Spec (CommRingCat.of C) ⟶ F.prestable.curve => e z) hu'⟩⟩
  obtain ⟨R, _, _, _, i, _, M, v, hi, hs, hv⟩ := actualStableMarked_socle_point_chart
    x hm hk F a hr w U ho hz
  exact (restrict_point x hx hm hk F a L' M u' v hj' hi (fun _ h => (hs h).2)
    (hu'.trans hv.symm)).trans (restrict_point x hx hm hk F a L M u v hj hi
      (fun _ h => (hs h).1) (hu.trans hv.symm)).symm

namespace ActualStableMarkedSoclePoint

variable {w} {q : Spec (CommRingCat.of C[ε]) ⟶ F.prestable.curve}
    (H : ActualStableMarkedSoclePoint x hx hm hk F a w q)

include H in
/-- Naturality holds for every map of reduced rings, without a locality condition. -/
theorem comp {D : Type} [CommRing D] [_root_.IsReduced D] (v : C →+* D) :
    ActualStableMarkedSoclePoint x hx hm hk F a (actualSocleArrow v ≫ w)
      (actualSocleArrow (actualSocleDualMap v) ≫ q) := by
  obtain ⟨A, _, _, _, j, _, L, u, hj, rfl, rfl⟩ := H
  refine ⟨A, inferInstance, inferInstance, inferInstance, j, inferInstance, L, v.comp u,
    hj, ?_, ?_⟩
  · rw [arrow_comp, Category.assoc]
  · rw [← L.test_comp x hx hm hk u v, arrow_comp, Category.assoc]

include H in
/-- The original map is the closed reduction of the infinitesimal point. -/
theorem reduction :
    actualSocleArrow (fstHom C C C).toRingHom ≫ q = w := by
  obtain ⟨A, _, _, _, j, _, L, u, _, rfl, rfl⟩ := H
  rw [← Category.assoc, ← arrow_comp]
  rfl

end ActualStableMarkedSoclePoint

end WP.AlgebraicGeometry.MarkedCurves
