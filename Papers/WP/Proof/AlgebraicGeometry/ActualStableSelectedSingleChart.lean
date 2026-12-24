import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedPresentedAtlas

/-! Iterating the smooth marked complement of the universal curve of a represented locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)
private abbrev Objects (g n : ℕ) := StableMarkedFamilyOver ground g n

variable {g n m : ℕ} {i : Fin m ↪ Fin n} {Y : Objects g n}

/-- Over any test where the chosen marks stay stable the comparison is represented
by the test scheme itself, with its universal isomorphism. -/
structure Single (i : Fin m ↪ Fin n) (Y : Objects g n) : Prop where
  presented : LocallyOfFinitePresentation Y.ground
  stable : StaysStable i Y.family
  classify : ∀ {T : Scheme.{0}} (q : T ⟶ ground) (D : StableMarkedCurveFamily T g n),
    StaysStable i D → ∃ (P : Scheme.{0}) (C : MarkedChartSpan q Y.ground D Y.family P),
      C.Universal ∧ IsIso C.left

namespace Single

theorem succ (h : Single i Y) : Single (i.trans Fin.castSuccEmb) (extend Y) := by
  refine ⟨?_, stable_family i _ h.stable, ?_⟩
  · have := h.presented
    have := Y.family.prestable.lfp
    have : IsOpenImmersion (point Y.family) := inferInstance
    change LocallyOfFinitePresentation
      ((point Y.family ≫ Y.family.prestable.projection) ≫ Y.ground)
    infer_instance
  intro T q D hD
  let B := actualStableSelectedMarks Fin.castSuccEmb D (stable_last i D hD)
  have hB : StaysStable i B := by
    intro K _ _ y
    exact hD K y
  obtain ⟨P, C, hc, he⟩ := h.classify q B hB
  exact ⟨P, MarkedChartSpan.Nodal.withExtra D Y.family B.stable C,
    MarkedChartSpan.Nodal.universal_withExtra D Y.family B.stable C hc, he⟩

theorem iterate (h : Single (Function.Embedding.refl _) Y) (hn : n ≤ m) :
    ∃ Z : Objects g m, Single (Fin.castLEEmb hn) Z := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨Y, h⟩
  | succ m hm ih =>
    obtain ⟨Z, hZ⟩ := ih
    exact ⟨_, hZ.succ⟩

variable {T W : Scheme.{0}} {q : T ⟶ ground} {D : StableMarkedCurveFamily T g n}
    (C : MarkedChartSpan q Y.ground D Y.family W)

theorem unique (h : Single i Y) (hc : C.Universal) {V : Scheme.{0}} (s : V ⟶ T)
    (hV : StaysStable i (cartesianStableFamily D s)) :
    ∃! f : V ⟶ W, f ≫ C.left = s := by
  obtain ⟨R, B, hb, he⟩ := h.classify (s ≫ q) (cartesianStableFamily D s) hV
  obtain ⟨p, hp⟩ := C.universal_pullback_left s B hc hb
  refine ⟨inv B.left ≫ p, ?_, ?_⟩
  · change (inv B.left ≫ p) ≫ C.left = s
    rw [Category.assoc, hp.w, IsIso.inv_hom_id_assoc]
  intro f hf
  have hw : f ≫ C.left = 𝟙 V ≫ s := by rw [Category.id_comp, hf]
  have hl : hp.lift f (𝟙 V) hw = inv B.left := by
    apply (cancel_mono B.left).mp
    rw [hp.lift_snd, IsIso.inv_hom_id]
  exact (hp.lift_fst _ _ hw).symm.trans (congrArg (· ≫ p) hl)

theorem toPresented (h : Single i Y) : Presented i (fun _ : Unit => Y) := by
  refine ⟨fun _ => h.presented, fun _ => h.stable, ?_⟩
  intro T q D hD
  obtain ⟨P, C, hc, he⟩ := h.classify q D hD
  exact ⟨fun _ => P, fun _ => C, fun _ => hc, fun _ => inferInstanceAs (Etale C.left),
    fun x => ⟨(), _, C.left.homeomorph.surjective x |>.choose_spec⟩⟩

theorem exact_image [LocallyOfFinitePresentation C.left] (h : Single i Y)
    (hc : C.Universal) {V : Scheme.{0}} (s : V ⟶ T) :
    StaysStable i (cartesianStableFamily D s) ↔ Set.range s ⊆ Set.range C.left := by
  constructor
  · intro hv
    obtain ⟨f, hf, _⟩ := h.unique C hc s hv
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, congrArg (fun w => w x) hf⟩
  intro hs K _ _ y
  apply (at_pullback_iff i D s y).mpr
  exact stable_of_image i C h.stable (y ≫ s) (hs ⟨_, rfl⟩)

theorem open_immersion [LocallyOfFinitePresentation C.left] (h : Single i Y)
    (hc : C.Universal) : IsOpenImmersion C.left := by
  have : Etale C.left := h.toPresented.etale_of_selected () C hc
  let V : T.Opens := ⟨Set.range C.left, C.left.isOpenMap.isOpen_range⟩
  have hr : Set.range V.ι = Set.range C.left := V.range_ι
  let u := IsOpenImmersion.lift V.ι C.left hr.ge
  have hu : u ≫ V.ι = C.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨v, hv, _⟩ := h.unique C hc V.ι ((h.exact_image C hc V.ι).mpr hr.le)
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hu, hv, Category.id_comp]
  have huv : u ≫ v = 𝟙 _ := by
    apply (h.unique C hc C.left ((h.exact_image C hc C.left).mpr Set.Subset.rfl)).unique
    · rw [Category.assoc, hv, hu]
    exact Category.id_comp _
  let : IsIso u := ⟨v, huv, hvu⟩
  rw [← hu]
  infer_instance

end Single

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
