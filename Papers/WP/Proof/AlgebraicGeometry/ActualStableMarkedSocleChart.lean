import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineChartRingReadout
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Read infinitesimal automorphisms of actual relative curves on their affine open charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {B : Type} [CommRing B] [IsLocalRing B] {X : Scheme.{0}}
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)

private abbrev qt {R : Type} [CommRing R] (z : R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {z})))

private abbrev ringMap {R T : Type} [CommRing R] [CommRing T] [Algebra B R] [Algebra B T]
    (u : R →ₐ[B] T) := Spec.map (CommRingCat.ofHom u.toRingHom)

include hm hk in
private theorem qt_surjective : Surjective (qt x) := by
  constructor
  intro P
  let i := Ideal.Quotient.mk (Ideal.span {x})
  change P ∈ Set.range (PrimeSpectrum.comap i)
  rw [range_comap_of_surjective _ i Ideal.Quotient.mk_surjective, PrimeSpectrum.mem_zeroLocus]
  rw [show RingHom.ker i = Ideal.span {x} from Ideal.mk_ker]
  apply Ideal.span_le.mpr
  exact Set.singleton_subset_iff.mpr ((P.isPrime.mem_or_mem_of_mul_eq_zero (hk x hm)).elim id id)

variable {A : Type} [CommRing A] [Algebra B A]

private abbrev I (A : Type) [CommRing A] [Algebra B A] :=
  Ideal.span ({algebraMap B A x} : Set A)

/-- An affine coordinate map coming from the actual family automorphism,
together with its reduction on the original chart. -/
structure ActualSocleAffineLift (a : X ⟶ X) (j : Spec (CommRingCat.of A) ⟶ X) where
  f : A →ₐ[B] A
  chart_eq : ringMap f ≫ j = j ≫ a
  reduction : (Ideal.Quotient.mkₐ B (I x A)).comp f =
    IsScalarTower.toAlgHom B A (A ⧸ I x A)

omit [IsLocalRing B] in
private theorem reduction_square :
    ∃ u : Spec (CommRingCat.of (A ⧸ I x A)) ⟶
        Spec (CommRingCat.of (B ⧸ Ideal.span {x})),
      qt (algebraMap B A x) ≫ Spec.algebraMap B A = u ≫ qt x := by
  have h : Ideal.span {x} ≤ (I x A).comap (algebraMap B A) := by
    apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton_self _)
  let u := Ideal.quotientMap (I x A) (algebraMap B A) h
  refine ⟨Spec.map (CommRingCat.ofHom u), ?_⟩
  rw [qt, Spec.algebraMap, qt, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

include hm hk in
/-- An automorphism that restricts to the identity modulo the socle element
preserves every open chart and gives a lift of the identity on its ring. -/
theorem actualSocleAffineLift_exists (p : X ⟶ Spec (CommRingCat.of B))
    (a : X ⟶ X) (ha : a ≫ p = p)
    (hred : pullback.fst p (qt x) ≫ a = pullback.fst p (qt x))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.algebraMap B A) :
    Nonempty (ActualSocleAffineLift x a j) := by
  let _ : Surjective (qt x) := qt_surjective x hm hk
  let v := pullback.fst p (qt x)
  let _ : Surjective v := inferInstanceAs (Surjective (pullback.fst p (qt x)))
  have fixed (z : X) : a z = z := by
    obtain ⟨w, rfl⟩ := v.surjective z
    exact congrArg (fun f : pullback p (qt x) ⟶ X => f w) hred
  have hsub : Set.range (j ≫ a) ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, (fixed (j z)).symm⟩
  let b := IsOpenImmersion.lift j (j ≫ a) hsub
  have hb : b ≫ j = j ≫ a := IsOpenImmersion.lift_fac _ _ _
  have hb' : b ≫ Spec.algebraMap B A = Spec.algebraMap B A := by
    rw [← hj, ← Category.assoc, hb, Category.assoc, ha]
  let f : A →ₐ[B] A := actualAffineOverAlgHom b hb'
  have hf : ringMap f ≫ j = j ≫ a :=
    (congrArg (· ≫ j) (actualAffineOverAlgHom_specMap b hb')).trans hb
  refine ⟨⟨f, hf, ?_⟩⟩
  obtain ⟨u, hu⟩ := reduction_square (A := A) x
  let w := qt (algebraMap B A x)
  let t := pullback.lift (w ≫ j) u (by rw [Category.assoc, hj]; exact hu)
  have he : w ≫ ringMap f = w := by
    apply (cancel_mono j).mp
    rw [Category.assoc, hf, ← Category.assoc, ← show t ≫ v = w ≫ j from pullback.lift_fst _ _ _,
      Category.assoc, show v ≫ a = v from hred]
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I x A))) ≫
    Spec.map (CommRingCat.ofHom f.toRingHom) = _ at he
  rw [← Spec.map_comp] at he
  exact AlgHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective he) z

namespace ActualSocleAffineLift

variable {a : X ⟶ X} {j : Spec (CommRingCat.of A) ⟶ X}
    (L : ActualSocleAffineLift x a j)

include hx hm hk in
/-- The actual displacement on a flat chart, valued in its closed fibre. -/
def displacement [Module.Flat B A] : Derivation B A
    (A ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B A)) :=
  actualSocleDisplacement A x hx hm hk L.f L.reduction

include hx hm hk in
/-- Vanishing of the displacement detects the identity on the chart. -/
theorem displacement_zero_iff [Module.Flat B A] [Mono j] :
    L.displacement x hx hm hk = 0 ↔ j ≫ a = j := by
  rw [displacement, actualSocleDisplacement_zero_iff]
  constructor
  · intro he
    rw [← L.chart_eq, he, show ringMap (AlgHom.id B A) = 𝟙 _ from Spec.map_id _, Category.id_comp]
  · intro he
    have H : ringMap L.f = ringMap (AlgHom.id B A) := by
      apply (cancel_mono j).mp
      rw [L.chart_eq, he, show ringMap (AlgHom.id B A) = 𝟙 _ from Spec.map_id _, Category.id_comp]
    exact AlgHom.ext fun z => ConcreteCategory.congr_hom (Spec.map_injective H) z

include hx hm hk in
/-- A section of this chart fixed by the family arrow is a zero of the displacement. -/
theorem displacement_mark [Module.Flat B A] [Mono j]
    (u : A →ₐ[B] B) (hu : (ringMap u ≫ j) ≫ a = ringMap u ≫ j) (z : A) :
    actualSocleFibreMap A u (L.displacement x hx hm hk z) = 0 := by
  apply actualSocleDisplacement_mark_zero
  have he : ringMap u ≫ ringMap L.f = ringMap u := by
    apply (cancel_mono j).mp
    rw [Category.assoc, L.chart_eq, ← Category.assoc, hu]
  rw [ringMap, ringMap, ← Spec.map_comp] at he
  exact AlgHom.ext fun b => ConcreteCategory.congr_hom (Spec.map_injective he) b

include hx hm hk in
/-- The displacement annihilates all functions coming from a contraction
fixed by the original arrow, on every compatible affine chart of the target. -/
theorem displacement_contracted [Module.Flat B A] {Y : Scheme.{0}} (c : X ⟶ Y)
    (hc : a ≫ c = c) {R : Type} [CommRing R] [Algebra B R]
    (i : Spec (CommRingCat.of R) ⟶ Y) [Mono i]
    (u : R →ₐ[B] A) (hu : ringMap u ≫ i = j ≫ c) (z : R) :
    L.displacement x hx hm hk (u z) = 0 := by
  have he : ringMap L.f ≫ ringMap u = ringMap u := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hu, ← Category.assoc, L.chart_eq, Category.assoc, hc]
  rw [ringMap, ringMap, ← Spec.map_comp] at he
  have hf : L.f (u z) = u z := ConcreteCategory.congr_hom (Spec.map_injective he) z
  apply (actualSocleFibreEquiv A x hx hk).injective
  apply Subtype.ext
  rw [displacement, actualSocleDisplacement_spec, hf, sub_self, map_zero]
  rfl

include hx hm hk in
/-- Restrictions to smaller affine opens are compatible with the actual displacement. -/
theorem displacement_naturality [Module.Flat B A] [Mono j] {C : Type} [CommRing C]
    [Algebra B C] [Module.Flat B C] {k : Spec (CommRingCat.of C) ⟶ X}
    (M : ActualSocleAffineLift x a k) (u : A →ₐ[B] C) (hu : ringMap u ≫ j = k) (z : A) :
    actualSocleFibreMap A u (L.displacement x hx hm hk z) =
      M.displacement x hx hm hk (u z) := by
  apply actualSocleDisplacement_naturality
  have he : ringMap u ≫ ringMap L.f = ringMap M.f ≫ ringMap u := by
    apply (cancel_mono j).mp
    rw [Category.assoc, L.chart_eq, ← Category.assoc, hu,
      Category.assoc, hu, M.chart_eq]
  unfold ringMap at he
  rw [← Spec.map_comp, ← Spec.map_comp] at he
  exact AlgHom.ext fun b => ConcreteCategory.congr_hom (Spec.map_injective he) b

end ActualSocleAffineLift

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
    (a : F ⟶ F)

include hm hk in
/-- The actual marked automorphism reducing to the identity restricts to a lift
of the identity on every original affine open of the curve over the Artinian base. -/
theorem actualStableMarkedSocleChart
    (hred : (cartesianStableFamilyFunctor (qt x)).map a = 𝟙 _)
    (j : Spec (CommRingCat.of A) ⟶ F.prestable.curve) [IsOpenImmersion j]
    (hj : j ≫ F.prestable.projection = Spec.algebraMap B A) :
    Nonempty (ActualSocleAffineLift x a.iso.hom j) := by
  let i := qt x
  let w := pullback.fst F.prestable.projection i
  have e : ((cartesianStableFamilyFunctor i).map a).iso.hom ≫ w = w := by
    rw [show (cartesianStableFamilyFunctor i).map a = 𝟙 _ from hred]
    exact Category.id_comp _
  have e' : w ≫ a.iso.hom = w :=
    (a.cartesian_hom_fst i F.prestable.section_eq F.prestable.section_eq).symm.trans e
  exact actualSocleAffineLift_exists x hm hk F.prestable.projection a.iso.hom
    a.hom_over e' j hj

include hx hm hk in
/-- Every nontrivial marked automorphism trivial modulo the socle element gives a
nonzero derivation on an affine open chart of the original flat curve. -/
theorem actualStableMarked_exists_nonzero_socleDisplacement
    (hred : (cartesianStableFamilyFunctor (qt x)).map a = 𝟙 _) (hne : a ≠ 𝟙 F) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C) (_ : Module.Flat B C)
      (j : Spec (CommRingCat.of C) ⟶ F.prestable.curve) (_ : IsOpenImmersion j)
      (L : ActualSocleAffineLift x a.iso.hom j),
        j ≫ F.prestable.projection = Spec.algebraMap B C ∧ L.displacement x hx hm hk ≠ 0 := by
  by_contra H
  apply hne
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  let U := F.prestable.curve.affineOpenCover
  apply Scheme.Cover.hom_ext U.openCover
  intro i
  let C := U.X i
  let j := U.f i
  let p := F.prestable.projection
  let _ : Algebra B C := (Spec.preimage (j ≫ p)).hom.toAlgebra
  have hj : j ≫ p = Spec.algebraMap B C := (Spec.map_preimage (j ≫ p)).symm
  let _ : Flat p := F.prestable.flat
  have hflat : Flat (Spec.algebraMap B C) := by rw [← hj]; infer_instance
  let _ : Module.Flat B C := (HasRingHomProperty.Spec_iff (P := @Flat)).mp hflat
  obtain ⟨L⟩ := actualStableMarkedSocleChart (A := C) x hm hk F a hred j hj
  have he : L.displacement x hx hm hk = 0 := by
    by_contra hn
    exact H ⟨C, inferInstance, inferInstance, inferInstance, j, inferInstance, L, hj, hn⟩
  change j ≫ a.iso.hom = j ≫ 𝟙 _
  exact ((L.displacement_zero_iff x hx hm hk).mp he).trans (Category.comp_id j).symm

end WP.AlgebraicGeometry.MarkedCurves
