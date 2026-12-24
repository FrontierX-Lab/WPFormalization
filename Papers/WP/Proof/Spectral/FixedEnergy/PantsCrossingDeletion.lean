import Papers.WP.Proof.Spectral.FixedEnergy.PantsMomentDecomposition

/-! Removal of the actual pants implicated in intersections in Appendix V. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.RandomGeometry
open scoped Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (S : ℝ)

/-- All original waists of length at most (S) implicated in an intersection
with another original two-cusp waist in that window. Ordered pairs let us
record each implicated waist in the first slot. -/
def crossingPantsWaists : Finset (H.Primitive g n X) :=
  let _ := Fintype.ofFinite (IntersectingPantsPair T X S)
  Finset.univ.image (fun γ : IntersectingPantsPair T X S => γ.val 0)

/-- The literal deletion set is bounded by the count with already proved WP
mean (o(n^2/g)). -/
theorem crossingPantsWaists_card_le :
    (crossingPantsWaists T X S).card ≤ Nat.card (IntersectingPantsPair T X S) := by
  let _ := Fintype.ofFinite (IntersectingPantsPair T X S)
  rw [Nat.card_eq_fintype_card]
  unfold crossingPantsWaists
  exact (Finset.card_image_le (s := (Finset.univ : Finset (IntersectingPantsPair T X S)))).trans_eq
    Finset.card_univ

/-- A finite catalogue of remaining candidates consists of pairwise disjoint
original pants, and the loss is bounded by the ordered intersection count. -/
theorem remove_crossing_pants_waists
    (candidates : Finset (H.Primitive g n X))
    (hcandidates : candidates ⊆ H.shortPlanar X 2 S) :
    let kept := candidates \ crossingPantsWaists T X S
    (∀ γ ∈ kept, ∀ δ ∈ kept, γ ≠ δ → T.disjoint γ δ) ∧
      candidates.card ≤ kept.card + Nat.card (IntersectingPantsPair T X S) := by
  let _ := Fintype.ofFinite (IntersectingPantsPair T X S)
  let kept := candidates \ crossingPantsWaists T X S
  constructor
  · intro γ hγ δ hδ hne
    have hγ' := Finset.mem_sdiff.mp hγ
    have hδ' := Finset.mem_sdiff.mp hδ
    by_contra h
    let p : Fin 2 → H.Primitive g n X := Fin.cases γ (fun _ => δ)
    have hp : Function.Injective p := by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne he).elim
      · exact (hne he.symm).elim
      · rfl
    let q : IntersectingPantsPair T X S :=
      ⟨p,fun i => by
        fin_cases i
        · exact hcandidates hγ'.1
        · exact hcandidates hδ'.1, hp, h⟩
    exact hγ'.2 (Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩)
  · have hCard := Finset.card_sdiff_add_card_inter candidates (crossingPantsWaists T X S)
    have hsub : candidates ∩ crossingPantsWaists T X S ⊆ crossingPantsWaists T X S :=
      Finset.inter_subset_right
    exact hCard.ge.trans (Nat.add_le_add_left
      ((Finset.card_le_card hsub).trans (crossingPantsWaists_card_le T X S)) kept.card)

/-- The surviving representatives can be enumerated as one original
multicurve orbit, and every surviving waist has its actual two-cusp pants
leaf in that cut. -/
theorem crossing_trimmed_pants_orbit (hg : 1 ≤ g)
    (candidates : Finset (H.Primitive g n X))
    (hcandidates : candidates ⊆ H.shortPlanar X 2 S) :
    ∃ (k : ℕ) (κ : Fin k → H.Primitive g n X) (o : T.Orbit g n k),
      T.orbitMem o X κ ∧
      (∀ γ, γ ∈ candidates \ crossingPantsWaists T X S ↔ ∃ i, κ i = γ) ∧
      (∀ i, ∃ c : Fin (T.cut o).components, PantsLeafData (T.cut o) i c) ∧
      candidates.card ≤ k + Nat.card (IntersectingPantsPair T X S) := by
  let kept := candidates \ crossingPantsWaists T X S
  let k := kept.card
  let e : Fin k ≃ ↥kept := kept.equivFin.symm
  let κ : Fin k → H.Primitive g n X := fun i => (e i).val
  obtain ⟨hdis,hcard⟩ := remove_crossing_pants_waists T X S candidates hcandidates
  have hinj : Function.Injective κ := fun i j he => e.injective (Subtype.ext he)
  have hpants (i : Fin k) : ∃ U : Finset (Fin n), H.planarSide (κ i) = some U ∧ U.card = 2 :=
    ((H.mem_shortPlanar X 2 S _).mp (hcandidates (Finset.mem_sdiff.mp (e i).property).1)).2
  choose U hU hUc using hpants
  obtain ⟨o,ho,_⟩ := T.orbit_partition X κ hinj (fun i => H.planar_simple _ _ (hU i))
    (fun i j hij => hdis (κ i) (e i).property (κ j) (e j).property
      (fun he => hij (hinj he)))
  refine ⟨k,κ,o,ho,?_,?_,hcard⟩
  · intro γ
    constructor
    · intro hγ
      exact ⟨e.symm ⟨γ,hγ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨γ,hγ⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  · intro i
    obtain ⟨c,hc,_⟩ := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o)
      i (U i) ((T.planarSide_iff o X κ ho hg i (U i)).mp (hU i)) (hUc i)
    exact ⟨c,hc⟩

end WP.V5.Stage1.FixedEnergy
