import Papers.WP.Proof.Local.DeckPathBorel.Paths

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.Local.DeckPathBorel
open WP.V5.Local WP.V5.Local.Representation

/-- All ACTUAL varying deck translates satisfy the finite-path test on a
Borel event. This quantifies over the whole actual subgroup, not a chosen
countable enumeration or an unrelated fixed family. -/
theorem measurableSet_all_deck_paths {S I : Type*} [MeasurableSpace S]
    [MeasurableSpace I] [MeasurableEq I] [Countable I]
    (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (r : S → (I × PSL2) → (I × PSL2) → Prop)
    (hr : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | r p.1.1 p.1.2 p.2})
    (seed : S → I × PSL2) (hseed : Measurable seed)
    (target : S × PSL2 → I × PSL2) (htarget : Measurable target) :
    MeasurableSet {s | ∀ g : PSL2, g ∈ (Gamma s).val.group →
      Relation.ReflTransGen (deckEdge Gamma r s) (seed s) (target (s,g))} := by
  have hreach : MeasurableSet {p : S × PSL2 |
      Relation.ReflTransGen (deckEdge Gamma r p.1) (seed p.1) (target p)} := by
    exact (measurableSet_reflTransGen_deck Gamma hGamma r hr).preimage
      ((measurable_fst.prodMk (hseed.comp measurable_fst)).prodMk htarget)
  have hbad := measurableSet_exists_deck Gamma hGamma _ hreach.compl
  convert hbad.compl using 1
  ext s
  simp only [mem_ofPred_eq,mem_compl_iff,not_exists,not_and,not_not]

end WP.V5.Local.DeckPathBorel
