import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.ContourSplice

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

abbrev inducedInclusion (G : SimpleGraph V) (s : Set V) : G.induce s→g G :=
  ⟨Subtype.val,fun h => h⟩

lemma hom_mapDart_injective (f : G→g H) (hf : Function.Injective f) :
    Function.Injective f.mapDart := by
  intro d e he
  apply SimpleGraph.Dart.ext
  apply Prod.ext
  · apply hf
    exact congrArg (fun q : H.Dart => q.fst) he
  · apply hf
    exact congrArg (fun q : H.Dart => q.snd) he

lemma leaf_dart_cases {w v : V} (hwv : G.Adj w v) (hunique : ∀ x : V,G.Adj w x → x=v) (d : G.Dart) :
    d=⟨(w,v),hwv⟩ ∨ d=⟨(v,w),hwv.symm⟩ ∨ (d.fst≠w ∧ d.snd≠w) := by
  by_cases hf : d.fst=w
  · left
    have hs : d.snd=v := hunique d.snd (hf ▸ d.adj)
    apply SimpleGraph.Dart.ext
    exact Prod.ext hf hs
  · by_cases hs : d.snd=w
    · right;left
      have ht : d.fst=v := hunique d.fst (hs ▸ d.adj.symm)
      apply SimpleGraph.Dart.ext
      exact Prod.ext ht hs
    · exact Or.inr (Or.inr ⟨hf,hs⟩)

/-- Every dart not incident to the removed vertex is the image of an actual induced dart. -/
lemma dart_induced_preimage {w : V} (d : G.Dart) (hf : d.fst≠w) (hs : d.snd≠w) :
    ∃ e : (G.induce ({w}:Set V)ᶜ).Dart,
      (inducedInclusion G ({w}:Set V)ᶜ).mapDart e=d := by
  let a : ↥(({w}:Set V)ᶜ) := ⟨d.fst,by simpa using hf⟩
  let b : ↥(({w}:Set V)ᶜ) := ⟨d.snd,by simpa using hs⟩
  exact ⟨⟨(a,b),d.adj⟩,by apply SimpleGraph.Dart.ext;rfl⟩

lemma mapped_walk_dart_count [DecidableEq V] (s : Set V)
    {r : s} (q : (G.induce s).Walk r r) (e : (G.induce s).Dart) :
    ((q.map (inducedInclusion G s)).darts.count ((inducedInclusion G s).mapDart e))=q.darts.count e := by
  rw [SimpleGraph.Walk.darts_map]
  exact List.count_map_of_injective _ _ (hom_mapDart_injective _ Subtype.val_injective) _

lemma mapped_walk_leaf_dart_zero [DecidableEq V] {w : V}
    {r : ↥(({w}:Set V)ᶜ)} (q : (G.induce ({w}:Set V)ᶜ).Walk r r) (d : G.Dart)
    (hd : d.fst=w ∨ d.snd=w) :
    ((q.map (inducedInclusion G ({w}:Set V)ᶜ)).darts.count d)=0 := by
  rw [SimpleGraph.Walk.darts_map,List.count_eq_zero]
  intro hm
  obtain ⟨e,_,he⟩ := List.mem_map.mp hm
  rcases hd with hd | hd
  · have hf := congrArg (fun q : G.Dart => q.fst) he
    have hn : (e.fst:V)≠w := by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using e.fst.property
    exact hn (hf.trans hd)
  · have hs := congrArg (fun q : G.Dart => q.snd) he
    have hn : (e.snd:V)≠w := by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using e.snd.property
    exact hn (hs.trans hd)

end WP.V5.CoefficientsVolume.GraphCycleLowCount
