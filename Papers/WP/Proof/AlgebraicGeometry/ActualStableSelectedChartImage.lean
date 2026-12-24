import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedPresentedAtlas

/-! Actual representing schemes of the configuration charts.
The comparison images cut out their exact stable selection locus. -/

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

variable {i : Fin m ↪ Fin n} {Y : ι → M g n}
  {T S : Scheme.{0}} (q : T ⟶ U) (D : StableMarkedCurveFamily T g n)

/-- The marked comparisons are represented by étale schemes and the
joint image is detected by arbitrary tests, including nonreduced tests. -/
def Represents (i : Fin m ↪ Fin n) (Y : ι → M g n) (q : T ⟶ U)
    (D : StableMarkedCurveFamily T g n) : Prop :=
  ∃ V : ∀ k, Over (pullback q (Y k).ground),
    (∀ k, Nonempty ((actualStableChartComparison q (Y k).ground D (Y k).family).obj.RepresentableBy
      (V k))) ∧
    (∀ k, Etale ((V k).hom ≫ pullback.fst q (Y k).ground)) ∧
    ∀ {X : Scheme.{0}} (s : X ⟶ T), StaysStable i (cartesianStableFamily D s) ↔
      Set.range s ⊆ ⋃ k, Set.range ((V k).hom ≫ pullback.fst q (Y k).ground)

/-- Even when the original charts were only given on locally Noetherian
tests, the comparison image can be read on every further test. -/
theorem Atlas.image_iff (h : Atlas i Y) (P : ι → Scheme.{0})
    (C : ∀ k, MarkedChartSpan q (Y k).ground D (Y k).family (P k))
    (hc : ∀ k, (C k).Universal) (he : ∀ k, Etale (C k).left) (s : S ⟶ T) :
    StaysStable i (cartesianStableFamily D s) ↔
      Set.range s ⊆ ⋃ k, Set.range (C k).left := by
  constructor
  · intro hD
    rintro _ ⟨x,rfl⟩
    let u := S.fromSpecResidueField x
    let R : M g n :=
      ⟨_,inferInstance,(u ≫ s) ≫ q,cartesianStableFamily D (u ≫ s)⟩
    have hR : StaysStable i R.family := by
      intro K _ _ y
      apply (at_pullback_iff i D (u ≫ s) y).mpr
      rw [← Category.assoc]
      exact (at_pullback_iff i D s (y ≫ u)).mp (hD K (y ≫ u))
    obtain ⟨V,E,hc',_,hs⟩ := h.cover R hR
    obtain ⟨k,z,hz⟩ := hs (IsLocalRing.closedPoint (S.residueField x))
    obtain ⟨f,hf⟩ := (C k).universal_pullback_left (u ≫ s) (E k) (hc k) (hc' k)
    refine Set.mem_iUnion.mpr ⟨k,f z,?_⟩
    rw [← Scheme.Hom.comp_apply,hf.w,Scheme.Hom.comp_apply,hz,Scheme.Hom.comp_apply]
    exact congrArg s (S.fromSpecResidueField_apply x _)
  intro hs K _ _ y
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (hs ⟨y (IsLocalRing.closedPoint K),rfl⟩)
  have := he k
  exact (at_pullback_iff i D s y).mpr (stable_of_image i (C k) (h.stable k) (y ≫ s) hk)

private theorem of_etale (h : Atlas i Y) (hr : 2 < 2 * g + n)
    (ht : ∀ {W : Scheme.{0}} (k : ι)
      (C : MarkedChartSpan q (Y k).ground D (Y k).family W),
      LocallyOfFinitePresentation C.left → C.Universal → Etale C.left) :
    Represents i Y q D := by
  have := h.presented
  choose V hv using fun k => exists_actualStableChartPullback_finitePresentation
    q (Y k).ground D (Y k).family hr
  let e (k : ι) := (hv k).1.some
  let C (k : ι) := MarkedChartSpan.represented (e k)
  have hc (k : ι) : (C k).Universal := MarkedChartSpan.represented_universal (e k)
  have he (k : ι) : Etale (C k).left := ht k (C k) (hv k).2 (hc k)
  exact ⟨V,fun k => ⟨e k⟩,he,fun s => h.image_iff q D (fun k => (V k).left) C hc he s⟩

/-- The iterated configuration charts work on the whole locally
Noetherian moduli problem and have the specified joint image. -/
theorem Atlas.represents [IsLocallyNoetherian T] (h : Atlas i Y) (hr : 2 < 2 * g + n) :
    Represents i Y q D := by
  apply of_etale q D h hr
  intro W k C hp hc
  apply etale_of_selected i C hc (h.stable k)
  intro X _ s hs
  let R : M g n := ⟨X,inferInstance,s ≫ q,cartesianStableFamily D s⟩
  obtain ⟨P,E,he,ht,_⟩ := h.cover R hs
  exact ⟨P k,E k,he k,ht k⟩

/-- Arbitrary test schemes are allowed when the shorter charts are given
on arbitrary schemes. -/
theorem Presented.represents (h : Presented i Y) (hr : 2 < 2 * g + n) :
    Represents i Y q D := by
  apply of_etale q D (Presented.toAtlas Y h) hr
  intro W k C hp hc
  exact h.etale_of_selected k C hc

/-- An open subscheme represents preservation of stability without contraction. -/
theorem Represents.open_locus (h : Represents i Y q D) :
    ∃ W : T.Opens, ∀ {X : Scheme.{0}} (s : X ⟶ T),
      StaysStable i (cartesianStableFamily D s) ↔ Set.range s ⊆ W := by
  obtain ⟨V,_,he,hs⟩ := h
  refine ⟨⟨⋃ k, Set.range ((V k).hom ≫ pullback.fst q (Y k).ground),isOpen_iUnion ?_⟩,hs⟩
  intro k
  have := he k
  exact ((V k).hom ≫ pullback.fst q (Y k).ground).isOpenMap.isOpen_range

/-- One chart over the unmarked stack yields charts with arbitrarily
many marks over the exact locus where the first marking suffices. -/
theorem from_unmarked_represents (h : 2 < 2 * g) (Y : ι → M g 0)
    [∀ k, LocallyOfFinitePresentation (Y k).ground] (hy : chartAtlas Y) (hn : 1 ≤ n) :
    ∃ Z : ι → M g n, Atlas (Fin.castLEEmb hn) Z ∧
      ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] (s : X ⟶ U)
        (F : StableMarkedCurveFamily X g n), Represents (Fin.castLEEmb hn) Z s F := by
  obtain ⟨Z,hZ⟩ := from_unmarked h Y hy hn
  exact ⟨Z,hZ,fun s F => hZ.represents s F (by omega)⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
