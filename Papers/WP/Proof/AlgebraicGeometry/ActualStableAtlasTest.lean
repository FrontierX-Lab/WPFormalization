import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartIsomorphicTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableExpansionChartAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartIrreducibleImage

/-! Testing a fixed atlas on individual families, including non-Noetherian bases. -/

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

/-- The actual comparison spaces over this test family are étale and
jointly surjective. All the markings are retained in the universal spans. -/
def AtlasAt : Prop :=
  ∃ (P : ι → Scheme.{0})
    (C : ∀ i, MarkedChartSpan q (Y i).ground G (Y i).family (P i)),
    (∀ i, (C i).Universal) ∧ (∀ i, Etale (C i).left) ∧
      ∀ x : T, ∃ (i : ι) (z : P i), (C i).left z = x

variable {Y q G}

theorem AtlasAt.transport {H : StableMarkedCurveFamily T g n}
    (h : AtlasAt Y q G) (a : G ⟶ H) : AtlasAt Y q H := by
  obtain ⟨P, C, hu, he, hc⟩ := h
  exact ⟨P, fun i => (C i).changeTest (H := H) a,
    fun i => (C i).universal_changeTest (H := H) a (hu i), he, hc⟩

theorem AtlasAt.pull [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (h : AtlasAt Y q G) (s : S ⟶ T) (hr : 2 < 2 * g + n) :
    AtlasAt Y (s ≫ q) (cartesianStableFamily G s) := by
  obtain ⟨P, C, hc, he, hv⟩ := h
  choose W hw using fun i => exists_actualStableChartPullback_finitePresentation
    (s ≫ q) (Y i).ground (cartesianStableFamily G s) (Y i).family hr
  let e (i : ι) := (hw i).1.some
  let B (i : ι) := MarkedChartSpan.represented (e i)
  have hb (i : ι) : (B i).Universal := MarkedChartSpan.represented_universal (e i)
  choose f hf using fun i => (C i).universal_pullback_left s (B i) (hc i) (hb i)
  refine ⟨fun i => (W i).left, B, hb, ?_, ?_⟩
  · exact fun i => MorphismProperty.of_isPullback (P := @Etale) (hf i) (he i)
  intro x
  obtain ⟨i, z, hz⟩ := hv (s x)
  obtain ⟨w, _, hw⟩ := Scheme.exists_preimage_of_isPullback (hf i) z x hz
  exact ⟨i, w, hw⟩

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
