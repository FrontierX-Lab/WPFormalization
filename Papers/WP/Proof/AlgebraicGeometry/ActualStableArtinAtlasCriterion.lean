import Papers.WP.Proof.AlgebraicGeometry.ActualStableEtaleSpanExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalArtinEtale

/-! Testing an atlas only on complex curves and their small Artin extensions. -/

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

variable {Y} [∀ i, LocallyOfFinitePresentation (Y i).ground]

theorem finiteTypeEtaleTests_of_smallExtensions (hr : 2 < 2 * g + n)
    (h : ∀ i, SmallExtensionChart (Y i).ground (Y i).family) :
    FiniteTypeEtaleTests Y := by
  intro B _ _ _ D i W C hc
  let b := Spec.algebraMap ℂ B
  let _ : LocallyOfFiniteType b := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ B))
  obtain ⟨V, ⟨e⟩, hv⟩ := exists_actualStableChartPullback_finitePresentation
    b (Y i).ground D (Y i).family hr
  let E := MarkedChartSpan.represented e
  obtain ⟨a, ha, _⟩ := C.exists_iso E hc (MarkedChartSpan.represented_universal e)
  let _ : LocallyOfFinitePresentation E.left := hv
  let _ : LocallyOfFinitePresentation C.left := by rw [← ha]; infer_instance
  exact LocalArtinEtale.etale C.left b (SmallExtensionChart.condition (h i) hr C hc)

/-- On the entire stable range, existence through each complex curve and
the elementary local extension property together are equivalent to an
étale atlas on arbitrary complex test schemes. -/
theorem atlas_iff_complex_and_smallExtensions (hr : 2 < 2 * g + n) :
    (∀ {B : Scheme.{0}} (b : B ⟶ U) (D : StableMarkedCurveFamily B g n), AtlasAt Y b D) ↔
      CoversComplexCurves Y ∧ ∀ i, SmallExtensionChart (Y i).ground (Y i).family := by
  constructor
  · intro h
    exact ⟨((atlas_iff_complex_and_etale hr).mp h).1, smallExtension_of_atlas h⟩
  · rintro ⟨hv, he⟩
    exact (atlas_iff_complex_and_etale hr).mpr
      ⟨hv, finiteTypeEtaleTests_of_smallExtensions hr he⟩

theorem chartAtlas_iff_smallExtensions (hr : 2 < 2 * g + n) :
    chartAtlas Y ↔ CoversComplexCurves Y ∧
      ∀ i, SmallExtensionChart (Y i).ground (Y i).family := by
  rw [← atlas_iff_complex_and_smallExtensions hr]
  exact ⟨fun h _ b D => atlasAt_of_finiteType Y b D hr ((chartAtlas_iff_finiteType Y hr).mp h),
    fun h D => h D.ground D.family⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
