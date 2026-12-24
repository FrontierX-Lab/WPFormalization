import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedAtlas

/-! Configuration charts on arbitrary test schemes. The infinitesimal
criterion and the iteration retain the actual comparison spaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n m : ℕ} {ι : Type}

/-- The stronger chart property testing arbitrary complex base schemes. -/
structure Presented (i : Fin m ↪ Fin n) (Y : ι → M g n) : Prop where
  presented : ∀ k, LocallyOfFinitePresentation (Y k).ground
  stable : ∀ k, StaysStable i (Y k).family
  cover : ∀ {T : Scheme.{0}} (q : T ⟶ U) (D : StableMarkedCurveFamily T g n),
    StaysStable i D →
    ∃ (P : ι → Scheme.{0})
      (C : ∀ k, MarkedChartSpan q (Y k).ground D (Y k).family (P k)),
      (∀ k, (C k).Universal) ∧ (∀ k, Etale (C k).left) ∧
        ∀ x : T, ∃ (k : ι) (z : P k), (C k).left z = x

namespace Presented

variable (Y : ι → M g n)

theorem toAtlas {i : Fin m ↪ Fin n} (h : Presented i Y) : Atlas i Y :=
  ⟨h.presented,h.stable,fun X => h.cover X.ground X.family⟩

theorem start [∀ k, LocallyOfFinitePresentation (Y k).ground]
    (h : ∀ {T : Scheme.{0}} (q : T ⟶ U) (D : StableMarkedCurveFamily T g n),
      ∃ (P : ι → Scheme.{0})
        (C : ∀ k, MarkedChartSpan q (Y k).ground D (Y k).family (P k)),
        (∀ k, (C k).Universal) ∧ (∀ k, Etale (C k).left) ∧
          ∀ x : T, ∃ (k : ι) (z : P k), (C k).left z = x) :
    Presented (Function.Embedding.refl _) Y := by
  refine ⟨fun _ => inferInstance,?_,fun q D _ => h q D⟩
  intro k K _ _ y
  exact (Y k).family.stable K y

theorem succ (i : Fin m ↪ Fin n) (h : Presented i Y) :
    Presented (i.trans Fin.castSuccEmb) (fun k => extend (Y k)) := by
  let h' := SelectedChart.succ Y i (toAtlas Y h)
  refine ⟨h'.presented,h'.stable,?_⟩
  intro T q D hD
  let B := actualStableSelectedMarks Fin.castSuccEmb D (stable_last i D hD)
  have hB : StaysStable i B := by
    intro K _ _ y
    exact hD K y
  obtain ⟨P,C,hc,he,hs⟩ := h.cover q B hB
  exact ⟨P,fun k => MarkedChartSpan.Nodal.withExtra D (Y k).family B.stable (C k),
    fun k => MarkedChartSpan.Nodal.universal_withExtra D (Y k).family B.stable (C k)
      (hc k),he,hs⟩

/-- Iterate the ordered configuration construction starting with an atlas
given on all tests, without requiring a finiteness condition on the tests. -/
theorem iterate (h : Presented (Function.Embedding.refl _) Y) (hn : n ≤ m) :
    ∃ Z : ι → M g m, Presented (Fin.castLEEmb hn) Z := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨Y,h⟩
  | succ m hm ih =>
    obtain ⟨Z,hZ⟩ := ih
    exact ⟨_,succ Z _ hZ⟩

variable {Y} {i : Fin m ↪ Fin n} (h : Presented i Y) {T W : Scheme.{0}} {q : T ⟶ U}
    {D : StableMarkedCurveFamily T g n} (k : ι)
    (C : MarkedChartSpan q (Y k).ground D (Y k).family W)

include h in
/-- Every comparison is étale on the whole moduli problem even though
surjectivity is asserted only over the selected open. -/
theorem etale_of_selected [LocallyOfFinitePresentation C.left] (hc : C.Universal) :
    Etale C.left := by
  apply EtaleTest.etale
  intro A _ I hI s x hx X u v hu
  obtain ⟨P,E,he,ht,_⟩ := h.cover (s ≫ q) (cartesianStableFamily D s)
    (stable_of_quotient i C (h.stable k) I hI s x hx)
  obtain ⟨f,hf⟩ := C.universal_pullback_left s (E k) hc (he k)
  have hp : Etale (pullback.snd C.left s) := by
    rw [← hf.isoPullback_inv_snd]
    have := ht k
    infer_instance
  rw [← hu.isoPullback_hom_snd]
  infer_instance

end Presented
end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
