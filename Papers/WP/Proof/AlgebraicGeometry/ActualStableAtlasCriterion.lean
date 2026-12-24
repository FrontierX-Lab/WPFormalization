import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasComplexPoints

/-! Separate the complex covering test from étaleness over finite type algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open WP.Geometry.Prestable

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type} {T S : Scheme.{0}} (Y : ι → M g n)
    (q : T ⟶ U) (G : StableMarkedCurveFamily T g n)

/-- This tests only étaleness. It makes no assumption on the image of an
individual comparison or on the union of these images. -/
def FiniteTypeEtaleTests : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of B)) g n)
    (i : ι) {W : Scheme.{0}}
    (C : MarkedChartSpan (Spec.algebraMap ℂ B) (Y i).ground D (Y i).family W),
    C.Universal → Etale C.left

variable {Y} [∀ i, LocallyOfFinitePresentation (Y i).ground]

theorem FiniteTypeEtaleTests.atlas (h : FiniteTypeEtaleTests Y)
    (hr : 2 < 2 * g + n) (hv : CoversComplexCurves Y) : FiniteTypeAtlasTests Y := by
  intro B _ _ _ D
  let b := Spec.algebraMap ℂ B
  let _ : LocallyOfFiniteType b := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ B))
  choose W hw using fun i => exists_actualStableChartPullback_finitePresentation
    b (Y i).ground D (Y i).family hr
  let e (i : ι) := (hw i).1.some
  let C (i : ι) := MarkedChartSpan.represented (e i)
  have hc (i : ι) : (C i).Universal := MarkedChartSpan.represented_universal (e i)
  have he (i : ι) : Etale (C i).left := h B D i (C i) (hc i)
  exact ⟨_, C, hc, he, hv.surjective _ C hc he⟩

/-- Both conditions are necessary, and together they give the full atlas
on every scheme by finite type descent and Zariski localization. -/
theorem atlas_iff_complex_and_etale (hr : 2 < 2 * g + n) :
    (∀ {B : Scheme.{0}} (b : B ⟶ U) (D : StableMarkedCurveFamily B g n), AtlasAt Y b D) ↔
      CoversComplexCurves Y ∧ FiniteTypeEtaleTests Y := by
  constructor
  · intro h
    constructor
    · intro D
      obtain ⟨P, C, _, _, hcov⟩ := h (𝟙 U) D
      obtain ⟨i, z, _⟩ := hcov (IsLocalRing.closedPoint ℂ)
      exact ⟨i, P i, ⟨C i⟩, ⟨z⟩⟩
    · intro B _ _ _ D i W C hc
      obtain ⟨P, E, hu, he, _⟩ := h (Spec.algebraMap ℂ B) D
      obtain ⟨a, ha, _⟩ := C.exists_iso (E i) hc (hu i)
      rw [← ha]
      have := he i
      infer_instance
  · rintro ⟨hv, ht⟩ B b D
    exact atlasAt_of_finiteType Y b D hr (ht.atlas hr hv)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
