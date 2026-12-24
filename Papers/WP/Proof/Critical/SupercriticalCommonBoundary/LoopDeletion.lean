import Papers.WP.Proof.Geometry.ActualCutCoarseningArea
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCheeger
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.MinimalSeparating

/-! Regluing redundant loops on the same two original complementary pieces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w z

namespace WP.V5.CommonBoundary

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.EndpointCuts WP.V5.EndpointWaists WP.V5.Stage1.CoherentLift WP.V5.CompetingCuts
open scoped Classical BigOperators ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)

include AC Cuts RG in
/-- In a two-component physical cut retain exactly the curves adjacent to
both components. Regluing every other curve preserves each side's area
and weakly decreases the total length, on the same original surface. -/
theorem original_two_component_cut_reglue_loops
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (p : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (hp : T.orbitMem p X f)
    (hcard : (T.cut p).components = 2) :
    ∃ (q : ℕ) (ι : Fin q ↪ Fin r), 0 < q ∧
      (∀ e, e ∈ range ι ↔ (T.cut p).edgeVertex (e, 0) ≠ (T.cut p).edgeVertex (e, 1)) ∧
      PhysicalCommonBoundary A (f ∘ ι) ∧
      (∑ i, H.length (f (ι i))) ≤ ∑ e, H.length (f e) ∧
      ∃ e : ConnectedComponents (cutComplement A f) ≃ ConnectedComponents (cutComplement A (f ∘ ι)),
        ∀ c, (A.model g n X).surface.area (physicalComponentRegion A f c) =
          (A.model g n X).surface.area (physicalComponentRegion A (f ∘ ι) (e c)) := by
  let D := T.cut p
  let F := Finset.univ.filter (fun e : Fin r => D.edgeVertex (e, 0) ≠ D.edgeVertex (e, 1))
  have hExists : ∃ e, D.edgeVertex (e, 0) ≠ D.edgeVertex (e, 1) := by
    by_contra! hl
    let a := Fin.cast hcard.symm (0 : Fin 2)
    let b := Fin.cast hcard.symm (1 : Fin 2)
    have hPathEq {v w : Fin D.components}
        (hPath : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) v w) : v = w := by
      induction hPath with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨_, _, e, he | he⟩ := hstep
        · exact ih.trans (he.1.symm.trans ((hl e).trans he.2))
        · exact ih.trans (he.1.symm.trans ((hl e).symm.trans he.2))
    have hEq := hPathEq ((T.cut_connected p).2 a (Finset.mem_univ _) b (Finset.mem_univ _))
    exact (by decide : (0 : Fin 2) ≠ 1) ((Fin.cast_injective hcard.symm) hEq)
  obtain ⟨e₀, he₀⟩ := hExists
  have hq : 0 < F.card := Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  let v : Fin F.card ≃ F := by simpa only [Fintype.card_coe] using (Fintype.equivFin F).symm
  let ι : Fin F.card ↪ Fin r := v.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hRange (e : Fin r) : e ∈ range ι ↔ D.edgeVertex (e, 0) ≠ D.edgeVertex (e, 1) := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_filter.mp (v i).property).2
    · intro he
      let e' : F := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      exact ⟨v.symm e', congrArg Subtype.val (v.apply_symm_apply e')⟩
  let o := RG.restrictOrbit ι p
  let E := T.cut o
  have ho : T.orbitMem o X (f ∘ ι) := RG.orbitMem_restrict ι p X f hp
  obtain ⟨glue⟩ : Nonempty (D.Gluing ι E) := RG.cut_restrict ι p
  have hLoop (e : Fin r) (he : e ∉ range ι) :
      D.edgeVertex (e, 0) = D.edgeVertex (e, 1) := by
    by_contra h
    exact he ((hRange e).mpr h)
  have hFiberEq {a b : Fin D.components}
      (hPath : Relation.ReflTransGen (D.DeletedAdjacent ι) a b) : a = b := by
    induction hPath with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨e, he, hends | hends⟩ := hstep
      · exact ih.trans (hends.1.symm.trans ((hLoop e he).trans hends.2))
      · exact ih.trans (hends.1.symm.trans ((hLoop e he).symm.trans hends.2))
  have hInj : Function.Injective glue.vertexMap :=
    fun a b hab => hFiberEq (glue.fiber_connected a b hab)
  let vG := Equiv.ofBijective glue.vertexMap ⟨hInj, glue.vertex_surjective⟩
  have hCard : Fintype.card (Fin D.components) = Fintype.card (Fin E.components) :=
    Fintype.card_congr vG
  have hTwo : TwoSide E := by
    have hCount : E.components = D.components := by simpa only [Fintype.card_fin] using hCard.symm
    refine ⟨hCount.trans hcard, ?_⟩
    intro i h
    have hne := (hRange (ι i)).mp (mem_range_self _)
    rw [glue.edge_eq i 0, glue.edge_eq i 1] at h
    cases hn : glue.flip i
    · exact hne (hInj (by simpa [hn] using h))
    · have he : D.edgeVertex (ι i, 1) = D.edgeVertex (ι i, 0) := hInj (by simpa [hn] using h)
      exact hne he.symm
  have hCommon := physical_common_boundary_of_descriptor A T AC Cuts o X (f ∘ ι) ho hTwo
  let m := actualRefinementParent AC Cuts ι hp ho
  have hM : Function.Injective m := fun a b h =>
    hInj ((actual_refinement_parent_eq_iff_gluing AC Cuts ι hp ho glue a b).mp h)
  let eM := Equiv.ofBijective m ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hM, hCard⟩)
  let Fine := Cuts.cut p X f hp
  let Coarse := Cuts.cut o X (f ∘ ι) ho
  let eC := Fine.componentEquiv.trans (eM.trans Coarse.componentEquiv.symm)
  refine ⟨F.card, ι, hq, hRange, hCommon, ?_, eC, ?_⟩
  · rw [← Finset.sum_map _ ι (fun e => H.length (f e))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => (H.length_pos (f e)).le)
  have hAreas (a : Fin D.components) :
      (Coarse.piece (m a)).model.surface.area univ = (Fine.piece a).model.surface.area univ := by
    have hFiber : Finset.univ.filter (fun b => m b = m a) = {a} := by
      ext b
      simp [hM.eq_iff]
    apply le_antisymm
    · let l := chosenSourceLift (A.model g n X).surface
      have h := actual_coarsening_area_le_fine_fiber AC Cuts ι hp ho l (m a)
      change _ ≤ ∑ b ∈ Finset.univ.filter (fun b => m b = m a),
        (Fine.piece b).model.surface.area univ at h
      simpa only [hFiber, Finset.sum_singleton] using h
    · rw [← (Cuts.region p X f hp a).area_image,
        ← (Cuts.region o X (f ∘ ι) ho (m a)).area_image]
      exact measure_mono (actualRefinementParent_subset AC Cuts ι hp ho a)
  intro c
  obtain ⟨a, rfl⟩ := Fine.componentEquiv.symm.surjective c
  have hC : eC (Fine.componentEquiv.symm a) = Coarse.componentEquiv.symm (m a) := by
    simp [eC, eM]
  rw [hC, ← actual_cut_component_region A T p X f hp Fine a,
    ← actual_cut_component_region A T o X (f ∘ ι) ho Coarse (m a),
    (Cuts.region p X f hp a).area_image, (Cuts.region o X (f ∘ ι) ho (m a)).area_image]
  exact (hAreas a).symm

include AC Cuts RG in
/-- The corrected Appendix L threshold has the original two-connected-side
meaning even if the presentation initially includes redundant loops. -/
theorem original_two_component_ratio_event_of_cut
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (p : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (hp : T.orbitMem p X f)
    (hcard : (T.cut p).components = 2) (u : ℝ)
    (hRatio : ∀ c : ConnectedComponents (cutComplement A f),
      (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area (physicalComponentRegion A f c)).toReal) :
    X ∈ physicalCommonBoundaryRatioEvent A g n u := by
  obtain ⟨q, ι, hq, _, hCommon, hLen, e, hArea⟩ :=
    original_two_component_cut_reglue_loops A T AC Cuts RG p f hp hcard
  let o := RG.restrictOrbit ι p
  have ho : T.orbitMem o X (f ∘ ι) := RG.orbitMem_restrict ι p X f hp
  refine ⟨q, hq, f ∘ ι, T.orbit_injective o X _ ho, ?_, ?_, hCommon, ?_⟩
  · exact fun i => (AC.simple_iff g n X _).mp (T.orbit_simple o X _ ho i)
  · intro i j hij
    exact (AC.disjoint_iff g n X _ _ ((T.orbit_injective o X _ ho).ne hij)).mp
      (T.orbit_disjoint o X _ ho i j hij)
  · intro c
    obtain ⟨b, rfl⟩ := e.surjective c
    rw [← hArea b]
    exact hLen.trans (hRatio b)

/-- The two-connected-component geodesic cut test, with redundant loops
permitted in the cut family as in the original definition of \(H\). -/
def twoConnectedGeodesicRatioEvent (g n : ℕ) (u : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ (r : ℕ), 0 < r ∧ ∃ f : Fin r → H.Primitive g n X,
    Function.Injective f ∧
    (∀ i, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f i))) ∧
    (∀ i j, i ≠ j → Disjoint
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f i)))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f j)))) ∧
    Nat.card (ConnectedComponents (cutComplement A f)) = 2 ∧
    ∀ c : ConnectedComponents (cutComplement A f),
      (∑ i, H.length (f i)) ≤ u * ((A.model g n X).surface.area (physicalComponentRegion A f c)).toReal}

include T AC Cuts RG in
theorem twoConnectedGeodesicRatioEvent_eq_commonBoundary (g n : ℕ) (u : ℝ) :
    twoConnectedGeodesicRatioEvent A g n u = physicalCommonBoundaryRatioEvent A g n u := by
  ext X
  constructor
  · rintro ⟨r, _, f, hi, hs, hd, hTwo, hRatios⟩
    have hs' : ∀ i, H.simple (f i) := fun i => (AC.simple_iff g n X _).mpr (hs i)
    have hd' : ∀ i j, i ≠ j → T.disjoint (f i) (f j) := fun i j h =>
      (AC.disjoint_iff g n X _ _ (hi.ne h)).mpr (hd i j h)
    obtain ⟨o, ho, _⟩ := T.orbit_partition X f hi hs' hd'
    exact original_two_component_ratio_event_of_cut A T AC Cuts RG o f ho
      ((cut_complement_component_card_eq_orbit A T AC Cuts o X f ho).symm.trans hTwo) u hRatios
  · rintro ⟨r, hr, f, hi, hs, hd, hCommon, hRatios⟩
    exact ⟨r, hr, f, hi, hs, hd, hCommon.1, hRatios⟩

/-- The original geodesic Cheeger infimum over cuts with two connected
complementary components. -/
def twoConnectedGeodesicCheegerInf {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ⨅ u : {q : ℝ // 0 ≤ q ∧ X ∈ twoConnectedGeodesicRatioEvent A g n q}, ENNReal.ofReal u.val

include T AC Cuts RG in
/-- The original infimum agrees exactly with the common-boundary
infimum used by the corrected bounds. -/
theorem twoConnectedGeodesicCheegerInf_eq_commonBoundary {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) :
    twoConnectedGeodesicCheegerInf A X = commonBoundaryCheegerInf A X := by
  unfold twoConnectedGeodesicCheegerInf commonBoundaryCheegerInf
  apply le_antisymm
  · refine le_iInf (fun q => ?_)
    have hm : X ∈ twoConnectedGeodesicRatioEvent A g n q.val := by
      rw [twoConnectedGeodesicRatioEvent_eq_commonBoundary A T AC Cuts RG]
      exact q.property.2
    exact iInf_le (fun u : {s : ℝ // 0 ≤ s ∧ X ∈ twoConnectedGeodesicRatioEvent A g n s} =>
      ENNReal.ofReal u.val) ⟨q.val, q.property.1, hm⟩
  · refine le_iInf (fun q => ?_)
    have hm : X ∈ physicalCommonBoundaryRatioEvent A g n q.val := by
      rw [← twoConnectedGeodesicRatioEvent_eq_commonBoundary A T AC Cuts RG]
      exact q.property.2
    exact iInf_le (fun u : {s : ℝ // 0 ≤ s ∧ X ∈ physicalCommonBoundaryRatioEvent A g n s} =>
      ENNReal.ofReal u.val) ⟨q.val, q.property.1, hm⟩

end WP.V5.CommonBoundary
