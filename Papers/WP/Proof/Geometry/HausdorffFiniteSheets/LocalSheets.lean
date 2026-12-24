import Papers.WP.Proof.Geometry.HausdorffFiniteSheets.MeasureOverlap
import Papers.WP.Proof.Geometry.LocalAreaGluing

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
namespace WP.V5.Stage1.FiniteSheetMeasure

/-- Genuine local image-measure preservation and at most two preimages
imply the global two-sheet measure bound on every Borel subset. The
multiplicity premise is ordinary pointwise geometry, not a source field. -/
theorem measure_le_twice_image_of_local_preservation
    {α : Type u} {β : Type v}
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : α → β) (hf : Continuous f)
    (hlocal : ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ InjOn f U ∧
      ∀ A ⊆ U, MeasurableSet A → ν (f '' A) = μ A)
    {s : Set α} (hs : MeasurableSet s)
    (htwo : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
      f a = f b → f a = f c → a = b ∨ a = c ∨ b = c) :
    μ s ≤ 2 * ν (f '' s) := by
  classical
  by_cases hα : Nonempty α
  · let : Nonempty α := hα
    choose U hU hx hinj hpres using hlocal
    obtain ⟨c,hc⟩ := isLindelof_univ.indexed_countable_subcover U hU (by
      intro x _
      exact mem_iUnion.mpr ⟨x,hx x⟩)
    let D : ℕ → Set α := fun n => s ∩ disjointed (fun k => U (c k)) n
    have hDs (n : ℕ) : D n ⊆ s := inter_subset_left
    have hDU (n : ℕ) : D n ⊆ U (c n) :=
      inter_subset_right.trans (disjointed_subset _ _)
    have hm (n : ℕ) : MeasurableSet (D n) :=
      hs.inter (MeasurableSet.disjointed (fun k => (hU (c k)).measurableSet) n)
    have hdis : Pairwise (fun i j => Disjoint (D i) (D j)) :=
      pairwise_disjoint_mono (disjoint_disjointed _) fun _ => inter_subset_right
    have hcover : (⋃ n, D n) = s := by
      simp only [D,←inter_iUnion,iUnion_disjointed,univ_subset_iff.mp hc,inter_univ]
    have him (n : ℕ) : MeasurableSet (f '' D n) :=
      (hm n).image_of_continuousOn_injOn hf.continuousOn ((hinj (c n)).mono (hDU n))
    have hthree : ∀ i j k : ℕ, i < j → j < k → ∀ y,
        y ∈ f '' D i → y ∈ f '' D j → y ∈ f '' D k → False := by
      intro i j k hij hjk y hyi hyj hyk
      obtain ⟨a,ha,hay⟩ := hyi
      obtain ⟨b,hb,hby⟩ := hyj
      obtain ⟨d,hd,hdy⟩ := hyk
      rcases htwo a (hDs i ha) b (hDs j hb) d (hDs k hd)
        (hay.trans hby.symm) (hay.trans hdy.symm) with hab | had | hbd
      · exact Set.disjoint_left.mp (hdis (ne_of_lt hij)) ha (hab.symm ▸ hb)
      · exact Set.disjoint_left.mp (hdis (ne_of_lt (hij.trans hjk))) ha (had.symm ▸ hd)
      · exact Set.disjoint_left.mp (hdis (ne_of_lt hjk)) hb (hbd.symm ▸ hd)
    calc
      μ s = ∑' n, μ (D n) := by rw [←measure_iUnion hdis hm,hcover]
      _ = ∑' n, ν (f '' D n) := by
        apply tsum_congr
        intro n
        exact (hpres (c n) (D n) (hDU n) (hm n)).symm
      _ ≤ 2 * ν (⋃ n, f '' D n) := tsum_measure_le_twice_union_of_no_triple ν _ him hthree
      _ = 2 * ν (f '' s) := by rw [←image_iUnion,hcover]
  · let : IsEmpty α := ⟨fun x => hα ⟨x⟩⟩
    have he : s = ∅ := by
      ext x
      exact isEmptyElim x
    simp only [he,image_empty,measure_empty,mul_zero,le_refl]

end WP.V5.Stage1.FiniteSheetMeasure
