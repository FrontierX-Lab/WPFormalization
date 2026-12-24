import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.LoopDeletion
import Papers.WP.Proof.Critical.CutBoundedComponentRealization
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPhysical

/-! Select the common boundary from an arbitrary coloring of the actual
ambient geodesic complementary pieces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w z

namespace WP.V5.CommonBoundary

open Set MeasureTheory WP WP.Critical WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.Critical.ShortConfiguration
open WP.Spectral.RelativeGeodesic
open scoped Classical ENNReal BigOperators

private theorem two_labels_cover {m : ℕ} (hm : m = 2) {a b : Fin m} (hne : a ≠ b)
    (c : Fin m) : c = a ∨ c = b := by
  subst m
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

private theorem actual_component_mass_eq {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    {o : T.Orbit g n r} {f : Fin r → H.Primitive g n X} {ho : T.orbitMem o X f}
    (C : CutComponentRealization A T o X f ho) (j : Fin (T.cut o).components) :
    (C.piece j).model.surface.area.real univ =
      2 * Real.pi * (complexity ((T.cut o).genus j) ((T.cut o).boundaryCount j) : ℝ) := by
  rw [measureReal_def, (C.piece j).model.gauss_bonnet, ENNReal.toReal_ofReal (by positivity),
    cutComponent_negativeEuler_eq_complexity C j]

private theorem actual_component_mass_total {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    {o : T.Orbit g n r} {f : Fin r → H.Primitive g n X} {ho : T.orbitMem o X f}
    (C : CutComponentRealization A T o X f ho) :
    vertexMass (T.cut o) (fun j => (C.piece j).model.surface.area.real univ) Finset.univ =
      (A.model g n X).surface.area.real univ := by
  have hEuler : (A.model g n X).negativeEuler = complexity g n := by
    have h := (A.model g n X).euler_eq
    rw [(A.topology g n X).1, (A.topology g n X).2, A.cusped] at h
    unfold complexity
    omega
  calc
    _ = 2 * Real.pi * (complexity g n : ℝ) := by
      unfold vertexMass
      simp_rw [actual_component_mass_eq A T C]
      rw [← Finset.mul_sum, ← Nat.cast_sum,
        CutGraphData.sum_complexity (T.cut o) (T.cut_stable o) (T.cut_euler o)]
    _ = _ := by
      rw [measureReal_def, (A.model g n X).gauss_bonnet, ENNReal.toReal_ofReal (by positivity), hEuler]

private theorem measurable_physical_component {g n r : ℕ}
    {X : G.Moduli g n (fun _ => 0)} (f : Fin r → H.Primitive g n X)
    (c : ConnectedComponents (cutComplement A f)) :
    MeasurableSet (physicalComponentRegion A f c) := by
  have hMeas : MeasurableSet (cutComplement A f) := by
    have h : cutComplement A f = ⋂ i, (pruningTrace A f i)ᶜ := by
      ext x
      simp [cutComplement, pruningTrace]
    rw [h]
    exact MeasurableSet.iInter fun i => (WP.Critical.PantsCluster.primitive_trace_isCompact (A.model g n X)
      (A.primitiveEquiv g n X (f i))).isClosed.measurableSet.compl
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have h : physicalComponentRegion A f (ConnectedComponents.mk x) =
      Subtype.val '' connectedComponent x := by
    ext p
    constructor
    · rintro ⟨hp, he⟩
      exact ⟨⟨p, hp⟩, ConnectedComponents.coe_eq_coe'.mp he, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, ConnectedComponents.coe_eq_coe'.mpr hq⟩
  rw [h]
  exact (MeasurableEmbedding.subtype_coe hMeas).measurableSet_image.mpr
    isClosed_connectedComponent.measurableSet

include AC Cuts in
/-- The corrected complete-surface comparison allows the two input
blocks to have several components. On the same surface the actual
retained common-boundary cut satisfies the same ratio threshold. -/
theorem original_ambient_partition_common_boundary_selection
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ}
    {X : G.Moduli g n (fun _ => 0)} (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X)
    (ho : T.orbitMem o X f) (U : Finset (Fin (T.cut o).components))
    (hU : U.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    let mass j := ((Cuts.cut o X f ho).piece j).model.surface.area.real univ
    vertexMass (T.cut o) mass U ≤ (A.model g n X).surface.area.real univ / 2 →
    boundaryLength (T.cut o) (H.length ∘ f) U ≤ u * vertexMass (T.cut o) mass U →
    ∃ (q : ℕ) (ι : Fin q ↪ Fin r), 0 < q ∧
      PhysicalCommonBoundary A (f ∘ ι) ∧
      ∀ c : ConnectedComponents (cutComplement A (f ∘ ι)),
        (∑ i, H.length (f (ι i))) ≤
          u * ((A.model g n X).surface.area (physicalComponentRegion A (f ∘ ι) c)).toReal := by
  dsimp only
  intro hHalf hBound
  let D := T.cut o
  let Fine := Cuts.cut o X f ho
  let mass (j : Fin D.components) := (Fine.piece j).model.surface.area.real univ
  have hm (j : Fin D.components) : 0 < mass j := by
    have hn : 0 < complexity (D.genus j) (D.boundaryCount j) := by
      have h := T.cut_stable o j
      change 2 < 2 * (T.cut o).genus j + (T.cut o).boundaryCount j at h
      dsimp [D, complexity]
      omega
    change 0 < (Fine.piece j).model.surface.area.real univ
    rw [actual_component_mass_eq A T Fine j]
    positivity
  have hLen (i : Fin r) : 0 ≤ (H.length ∘ f) i := (H.length_pos (f i)).le
  rw [← actual_component_mass_total A T Fine] at hHalf
  obtain ⟨V, hV, hVc, hVHalf, hRatio⟩ :=
    connected_cut_ratio_le D (T.cut_connected o) mass (H.length ∘ f) hm hLen U hU hHalf
  let Vc := Finset.univ \ V
  have hMassPos (W : Finset (Fin D.components)) (hW : W.Nonempty) : 0 < vertexMass D mass W :=
    Finset.sum_pos (fun i _ => hm i) hW
  have hSmall : vertexMass D mass V ≤ vertexMass D mass Vc := by
    have he := Finset.sum_sdiff (f := mass) (Finset.subset_univ V)
    change vertexMass D mass Vc + vertexMass D mass V = vertexMass D mass Finset.univ at he
    linarith only [he, hVHalf]
  have hL : boundaryLength D (H.length ∘ f) V ≤ u * vertexMass D mass V :=
    (div_le_iff₀ (hMassPos V hV.1)).mp
      (hRatio.trans ((div_le_iff₀ (hMassPos U hU)).mpr hBound))
  let K := D.crossingEdges V
  let i := K.orderIsoOfFin rfl
  let ι : Fin K.card ↪ Fin r := i.toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hRange (e : Fin r) : e ∈ range ι ↔ e ∈ K := by
    constructor
    · rintro ⟨j, rfl⟩
      exact (i j).property
    · intro h
      exact ⟨i.symm ⟨e, h⟩, congrArg Subtype.val (i.apply_symm_apply ⟨e, h⟩)⟩
  have hDel (e : Fin r) : e ∉ range ι ↔
      (D.edgeVertex (e, 0) ∈ V ↔ D.edgeVertex (e, 1) ∈ V) := by
    rw [hRange]
    simp only [K, MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold Xor
    tauto
  obtain ⟨a, ha⟩ := hV.1
  obtain ⟨b, hb⟩ := hVc.1
  have hb' : b ∉ V := (Finset.mem_sdiff.mp hb).2
  have hq : 0 < K.card := by
    by_contra! hk
    have hEmpty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hPath {c d : Fin D.components}
        (h : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) c d) :
        c ∈ V ↔ d ∈ V := by
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨_, _, e, h | h⟩ := hstep
        · have he := (hDel e).mp (by simp only [hRange, hEmpty, Finset.notMem_empty, not_false_eq_true])
          exact ih.trans (by simpa only [h.1, h.2] using he)
        · have he := (hDel e).mp (by simp only [hRange, hEmpty, Finset.notMem_empty, not_false_eq_true])
          exact ih.trans (by simpa only [h.1, h.2] using he.symm)
    exact hb' ((hPath ((T.cut_connected o).2 a (Finset.mem_univ _) b (Finset.mem_univ _))).mp ha)
  let p := RG.restrictOrbit ι o
  have hp : T.orbitMem p X (f ∘ ι) := RG.orbitMem_restrict ι o X f ho
  let Coarse := Cuts.cut p X (f ∘ ι) hp
  let parent := actualRefinementParent AC Cuts ι ho hp
  obtain ⟨R⟩ := RG.cut_restrict ι o
  have hCommon : PhysicalCommonBoundary A (f ∘ ι) := by
    exact physical_common_boundary_of_connected_blocks AC Cuts (ho := ho) V hV hVc
  have hCard : (T.cut p).components = 2 :=
    (cut_complement_component_card_eq_orbit A T AC Cuts p X (f ∘ ι) hp).symm.trans hCommon.1
  have hSame {S : Finset (Fin D.components)} (hS : D.ConnectedWithin S)
      (hUniform : ∀ c ∈ S, ∀ d ∈ S, c ∈ V ↔ d ∈ V) (c : Fin D.components) (hc : c ∈ S)
      (d : Fin D.components) (hd : d ∈ S) : parent c = parent d := by
    apply (actual_refinement_parent_eq_iff_gluing AC Cuts ι ho hp R c d).mpr
    have hPath {a b : Fin D.components} (h : Relation.ReflTransGen (D.AdjacentWithin S) a b) :
        R.vertexMap a = R.vertexMap b := by
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨ha, hb, e, h | h⟩ := hstep
        · have hMissing := (hDel e).mpr (by rw [h.1, h.2]; exact hUniform _ ha _ hb)
          have he := R.deleted_same_vertex e hMissing
          change R.vertexMap (D.edgeVertex (e, 0)) = R.vertexMap (D.edgeVertex (e, 1)) at he
          exact ih.trans (by simpa only [h.1, h.2] using he)
        · have hMissing := (hDel e).mpr (by rw [h.1, h.2]; exact (hUniform _ ha _ hb).symm)
          have he := (R.deleted_same_vertex e hMissing).symm
          change R.vertexMap (D.edgeVertex (e, 1)) = R.vertexMap (D.edgeVertex (e, 0)) at he
          exact ih.trans (by simpa only [h.1, h.2] using he)
    exact hPath (hS.2 _ hc _ hd)
  have hDiff : parent a ≠ parent b := by
    intro hh
    have hPath {c d : Fin D.components} (h : Relation.ReflTransGen (D.DeletedAdjacent ι) c d) :
        c ∈ V ↔ d ∈ V := by
      induction h with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨e, he, h | h⟩ := hstep
        · exact ih.trans (by simpa only [h.1, h.2] using (hDel e).mp he)
        · exact ih.trans (by simpa only [h.1, h.2] using ((hDel e).mp he).symm)
    have h := (actual_refinement_parent_eq_iff_gluing AC Cuts ι ho hp R a b).mp hh
    exact hb' ((hPath (R.fiber_connected a b h)).mp ha)
  let μ := (A.model g n X).surface.area
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (A.model g n X).surface.finite_area⟩
  have hDisjoint {i j : Fin D.components} (h : i ≠ j) :
      Disjoint (pruningPieceInterior Fine i) (pruningPieceInterior Fine j) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rw [pruningPieceInterior, Fine.image_eq] at hz hz'
    exact h (hz.choose_spec.symm.trans hz'.choose_spec)
  have hArea (S : Finset (Fin D.components)) (c : Fin (T.cut p).components)
      (hParents : ∀ a ∈ S, parent a = c) :
      vertexMass D mass S ≤ (Coarse.piece c).model.surface.area.real univ := by
    calc
      _ = μ.real (⋃ j ∈ S, pruningPieceInterior Fine j) := by
        rw [measureReal_biUnion_finset (fun _ _ _ _ h => hDisjoint h) (fun j _ => ?_)]
        · unfold vertexMass
          exact Finset.sum_congr rfl fun j _ =>
            (congrArg ENNReal.toReal (Cuts.region o X f ho j).area_image).symm
        · rw [pruningPieceInterior, actual_cut_component_region A T o X f ho Fine j]
          exact measurable_physical_component A f (Fine.componentEquiv.symm j)
      _ ≤ _ := by
        have he := congrArg ENNReal.toReal (Cuts.region p X (f ∘ ι) hp c).area_image
        change μ.real (pruningPieceInterior Coarse c) = (Coarse.piece c).model.surface.area.real univ at he
        rw [← he]
        refine measureReal_mono ?_ (measure_ne_top μ _)
        intro z hz
        obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp hz
        have hz' := actualRefinementParent_subset AC Cuts ι ho hp j hz
        rwa [show actualRefinementParent AC Cuts ι ho hp j = c from hParents j hj] at hz'
  have hA : vertexMass D mass V ≤ (Coarse.piece (parent a)).model.surface.area.real univ :=
    hArea V (parent a) fun j hj => hSame hV (fun _ h₁ _ h₂ => iff_of_true h₁ h₂) j hj a ha
  have hB : vertexMass D mass Vc ≤ (Coarse.piece (parent b)).model.surface.area.real univ :=
    hArea Vc (parent b) fun j hj => hSame hVc (fun _ h₁ _ h₂ =>
      iff_of_false (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).2) j hj b hb
  refine ⟨K.card, ι, hq, hCommon, ?_⟩
  intro j
  let c := Coarse.componentEquiv j
  rw [show j = Coarse.componentEquiv.symm c from (Coarse.componentEquiv.symm_apply_apply j).symm,
    ← actual_cut_component_region A T p X (f ∘ ι) hp Coarse c,
    (Cuts.region p X (f ∘ ι) hp c).area_image]
  have hLength : (∑ i, H.length (f (ι i))) = boundaryLength D (H.length ∘ f) V :=
    crossingFamily_length (o := o) (f := f) V
  have hSide : vertexMass D mass V ≤ (Coarse.piece c).model.surface.area.real univ := by
    rcases two_labels_cover hCard hDiff c with h | h
    · exact h.symm ▸ hA
    · exact h.symm ▸ (hSmall.trans hB)
  exact hLength.le.trans (hL.trans (mul_le_mul_of_nonneg_left hSide hu))

include AC Cuts in
/-- The complete original ratio threshold is unchanged when both
input sides may be unions of complementary geodesic pieces. -/
theorem original_ambient_partition_ratio_iff_common_boundary
    (RG : MulticurveRestrictionGeometry G H T) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (u : ℝ) (hu : 0 ≤ u) :
    (∃ (r : ℕ) (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X)
      (ho : T.orbitMem o X f) (U : Finset (Fin (T.cut o).components)),
      let mass j := ((Cuts.cut o X f ho).piece j).model.surface.area.real univ
      U.Nonempty ∧ vertexMass (T.cut o) mass U ≤ (A.model g n X).surface.area.real univ / 2 ∧
        boundaryLength (T.cut o) (H.length ∘ f) U ≤ u * vertexMass (T.cut o) mass U) ↔
      X ∈ physicalCommonBoundaryRatioEvent A g n u := by
  constructor
  · rintro ⟨r, o, f, ho, U, hU, hHalf, hRatio⟩
    obtain ⟨q, ι, hq, hCommon, hArea⟩ :=
      original_ambient_partition_common_boundary_selection A T AC Cuts RG o f ho U hU u hu hHalf hRatio
    let p := RG.restrictOrbit ι o
    have hp : T.orbitMem p X (f ∘ ι) := RG.orbitMem_restrict ι o X f ho
    refine ⟨q, hq, f ∘ ι, T.orbit_injective p X _ hp, ?_, ?_, hCommon, hArea⟩
    · exact fun j => (AC.simple_iff g n X _).mp (T.orbit_simple p X _ hp j)
    · intro j k h
      exact (AC.disjoint_iff g n X _ _ ((T.orbit_injective p X _ hp).ne h)).mp
        (T.orbit_disjoint p X _ hp j k h)
  · rintro ⟨r, _, f, hi, hs, hd, hCommon, hRatio⟩
    have hs' : ∀ i, H.simple (f i) := fun i => (AC.simple_iff g n X _).mpr (hs i)
    have hd' : ∀ i j, i ≠ j → T.disjoint (f i) (f j) := fun i j h =>
      (AC.disjoint_iff g n X _ _ (hi.ne h)).mpr (hd i j h)
    obtain ⟨o, ho, _⟩ := T.orbit_partition X f hi hs' hd'
    let D := T.cut o
    let Fine := Cuts.cut o X f ho
    let mass (j : Fin D.components) := (Fine.piece j).model.surface.area.real univ
    have hTwo := actual_common_boundary_descriptor A T AC Cuts o X f ho hCommon
    let e := finCongr hTwo.1
    have hTotal : vertexMass D mass Finset.univ = mass (e.symm 0) + mass (e.symm 1) := by
      unfold vertexMass
      rw [← e.symm.sum_comp mass, Fin.sum_univ_two]
    have hMin : ∃ a, mass a ≤ vertexMass D mass Finset.univ / 2 := by
      by_contra! h
      linarith only [h (e.symm 0), h (e.symm 1), hTotal]
    obtain ⟨a, ha⟩ := hMin
    have hCross : D.crossingEdges {a} = Finset.univ := by
      ext j
      simp only [MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      have hn : D.edgeVertex (j, 0) ≠ D.edgeVertex (j, 1) := hTwo.2 j
      rcases two_labels_cover hTwo.1 hn a with h | h
      · exact Or.inl ⟨h.symm, fun h' => hn (h.symm.trans h'.symm)⟩
      · exact Or.inr ⟨h.symm, fun h' => hn (h'.trans h)⟩
    have hPhys := hRatio (Fine.componentEquiv.symm a)
    rw [← actual_cut_component_region A T o X f ho Fine a, (Cuts.region o X f ho a).area_image] at hPhys
    refine ⟨r, o, f, ho, {a}, Finset.singleton_nonempty _, ?_, ?_⟩
    · rw [← actual_component_mass_total A T Fine]
      simpa only [vertexMass, Finset.sum_singleton] using ha
    · change boundaryLength D (H.length ∘ f) {a} ≤ u * vertexMass D mass {a}
      unfold WP.Spectral.RelativeGeodesic.boundaryLength vertexMass
      rw [hCross, Finset.sum_singleton]
      exact hPhys

end WP.V5.CommonBoundary
