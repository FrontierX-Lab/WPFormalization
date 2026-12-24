import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSlicePoint

/-! From versal parameter spaces to a small étale atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

local notation "K" => Spec (CommRingCat.of ℂ)

variable {T S R V W U A : Scheme.{0}} {g n : ℕ} {q : T ⟶ K} {p : S ⟶ K} {r : R ⟶ K}
    {G : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}
    {H : StableMarkedCurveFamily R g n}

open StableMarkedFamilyOver TopologicalSpace

/-- Once the original parameters cover complex curves and have lifts
along the small Artin extensions, one can choose a small family of slices
that is an actual étale atlas over every complex scheme. -/
theorem atlas {ι : Type} (Y : ι → Model g n) [∀ i, LocallyOfFiniteType (Y i).ground]
    (hr : 2 < 2 * g + n) (hc : CoversComplexCurves Y)
    (h : ∀ i, ∀ {T : Scheme.{0}} (r : T ⟶ K) [LocallyOfFiniteType r]
      (D : StableMarkedCurveFamily T g n) {P : Scheme.{0}}
      (C : MarkedChartSpan r (Y i).ground D (Y i).family P),
        C.Universal → Condition C.left r) :
    ∃ (J : Type) (Z : J → Model g n), (∀ j, LocallyOfFinitePresentation (Z j).ground) ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n), AtlasAt Z q D := by
  have hv (i : ι) : Versal (Y i).ground (Y i).family := by
    intro B b _ D P e
    exact h i b D (MarkedChartSpan.represented e) (MarkedChartSpan.represented_universal e)
  let J := Σ i : ι, {w : K ⟶ (Y i).base // w ≫ (Y i).ground = 𝟙 K}
  choose Z hZ hN hC using fun j : J => Versal.slice (hv j.1) hr j.2.1 j.2.2
  let hl : ∀ j, LocallyOfFinitePresentation (Z j).ground := fun j => by
    have := hZ j
    infer_instance
  refine ⟨J, Z, hl, (atlas_iff_complex_and_etale hr).mpr ⟨?_, ?_⟩⟩
  · intro D
    obtain ⟨i, L, hL⟩ := complex_point hr hc D
    let j : J := ⟨i, L.right, hL⟩
    exact ⟨j, K, hC j D L rfl, ⟨IsLocalRing.closedPoint ℂ⟩⟩
  intro B _ _ _ D i W C hU
  let b := Spec.algebraMap ℂ B
  let _ : LocallyOfFiniteType b := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ B))
  exact hN i b D C hU

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
