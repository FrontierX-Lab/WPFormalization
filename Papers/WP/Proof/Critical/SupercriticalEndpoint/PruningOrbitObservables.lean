import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedPairCount

/-! Borel observables computed from the complete short planar cut. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.EndpointCuts

open WP.External

universe u v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  {g n : ℕ}

open Classical in
/-- An orbit computes a length observable only when its tuple exhausts the
short planar waists. The supremum is zero if there is no such tuple. -/
def completePruningOrbitSup (δ : ℝ)
    (value : ∀ {r}, T.Orbit g n r → (Fin r → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ o : T.Orbit g n r,
    ⨆ f : {f : Fin r → H.Primitive g n X // T.orbitMem o X f},
      if (pruningWaists (H := H) X δ).card = r ∧
          (∀ i, ∃ S, (T.cut o).PlanarSide i S) ∧ ∀ i, H.length (f.val i) ≤ δ
      then value o (fun i => H.length (f.val i)) else 0

open Classical in
theorem complete_pruning_tuple_range
    (hg : 1 ≤ g) {r : ℕ} {o : T.Orbit g n r}
    {X : G.Moduli g n (fun _ => 0)} (f : Fin r → H.Primitive g n X)
    (ho : T.orbitMem o X f) {δ : ℝ}
    (hc : (pruningWaists (H := H) X δ).card = r)
    (hp : ∀ i, ∃ S, (T.cut o).PlanarSide i S) (hlen : ∀ i, H.length (f i) ≤ δ) :
    (Finset.univ.image f : Set (H.Primitive g n X)) = pruningWaists (H := H) X δ := by
  classical
  have hsub : Finset.univ.image f ⊆ pruningWaists (H := H) X δ := by
    intro γ hγ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨S, hS⟩ := hp i
    exact mem_pruningWaists.mpr ⟨hlen i, S, (T.planarSide_iff o X f ho hg i S).mpr hS⟩
  have hcard : (pruningWaists (H := H) X δ).card ≤ (Finset.univ.image f).card := by
    rw [hc, Finset.card_image_of_injective _ (T.orbit_injective o X f ho),
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.eq_of_subset_of_card_le hsub hcard]

/-- The strict superlevel set is a countable union of positivity events of
the original measurable orbit sums. This works with repeated orderings
of the same complete cut and does not use their multiplicities. -/
theorem measurable_completePruningOrbitSup (MI : MirzakhaniIntegration G H T) (δ : ℝ)
    (value : ∀ {r}, T.Orbit g n r → (Fin r → ℝ) → ℝ≥0∞)
    (hvalue : ∀ {r} (o : T.Orbit g n r), Measurable (value o)) :
    Measurable (completePruningOrbitSup T δ value) := by
  classical
  apply measurable_of_Ioi
  intro c
  let test {r : ℕ} (o : T.Orbit g n r) (x : Fin r → ℝ) : ℝ≥0∞ :=
    if (∀ i, x i ≤ δ) ∧ c < value o x then 1 else 0
  have htest {r : ℕ} (o : T.Orbit g n r) : Measurable (test o) := by
    apply Measurable.ite _ measurable_const measurable_const
    apply MeasurableSet.inter
    · change MeasurableSet {x : Fin r → ℝ | ∀ i, x i ≤ δ}
      have heq : {x : Fin r → ℝ | ∀ i, x i ≤ δ} = ⋂ i : Fin r, {x | x i ≤ δ} := by
        ext x
        simp
      rw [heq]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
    · exact measurableSet_Ioi.preimage (hvalue o)
  let event (r : ℕ) (o : T.Orbit g n r) :=
    {X : G.Moduli g n (fun _ => 0) | (pruningWaists (H := H) X δ).card = r} ∩
      {X | (∀ i, ∃ S, (T.cut o).PlanarSide i S)} ∩
      {X | 0 < T.orbitSum o (test o) X}
  have hevent (r : ℕ) (o : T.Orbit g n r) : MeasurableSet (event r o) := by
    apply MeasurableSet.inter
    · exact ((measurable_pruningWaists_card (H := H) δ)
        (measurableSet_singleton r)).inter (by
          by_cases h : ∀ i, ∃ S, (T.cut o).PlanarSide i S <;> simp [h])
    · exact measurableSet_Ioi.preimage (MI.orbitSum_measurable o _ (htest o))
  have heq : completePruningOrbitSup T δ value ⁻¹' Ioi c = ⋃ r, ⋃ o, event r o := by
    ext X
    simp only [mem_preimage, mem_Ioi, completePruningOrbitSup, lt_iSup_iff,
      mem_iUnion, event, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨r, o, f, hf⟩
      split at hf
      next h =>
        refine ⟨r, o, ⟨h.1, h.2.1⟩, ?_⟩
        have hOne : test o (fun i => H.length (f.val i)) = 1 :=
          ite_eq_left ⟨h.2.2, hf⟩
        have hle : test o (fun i => H.length (f.val i)) ≤ T.orbitSum o (test o) X :=
          ENNReal.le_tsum (f := fun w => test o (fun i => H.length (w.val i))) f
        rw [hOne] at hle
        exact zero_lt_one.trans_le hle
      next _ => exact (not_lt_of_ge (show 0 ≤ c from zero_le) hf).elim
    · rintro ⟨r, o, ⟨hrank, hp⟩, hsum⟩
      have hsome : ∃ f : {f : Fin r → H.Primitive g n X // T.orbitMem o X f},
          (∀ i, H.length (f.val i) ≤ δ) ∧ c < value o (fun i => H.length (f.val i)) := by
        by_contra hn
        have hz : T.orbitSum o (test o) X = 0 := by
          unfold MulticurveTopology.orbitSum
          exact ENNReal.tsum_eq_zero.mpr fun f => ite_eq_right (fun hf => hn ⟨f, hf⟩)
        exact (ne_of_gt hsum) hz
      obtain ⟨f, hlen, hv⟩ := hsome
      exact ⟨r, o, f, by rw [ite_eq_left ⟨hrank, hp, hlen⟩]; exact hv⟩
  rw [heq]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion (hevent r)

end WP.V5.EndpointCuts
