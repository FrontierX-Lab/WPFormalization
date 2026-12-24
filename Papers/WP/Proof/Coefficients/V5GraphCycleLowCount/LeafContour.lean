import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.InducedDarts

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

lemma extend_leaf_contour {w v : V} (hwv : G.Adj w v)
    (hunique : ∀ x : V,G.Adj w x → x=v)
    {r : ↥(({w}:Set V)ᶜ)} (q : (G.induce ({w}:Set V)ᶜ).Walk r r)
    (hcover : ∀ x : ↥(({w}:Set V)ᶜ),x∈q.support)
    (hcount : ∀ e : (G.induce ({w}:Set V)ᶜ).Dart,q.darts.count e=1) :
    ∃ p : G.Walk r.val r.val,(∀ x : V,x∈p.support) ∧ ∀ d : G.Dart,p.darts.count d=1 := by
  classical
  let q0 : G.Walk r.val r.val := q.map (inducedInclusion G ({w}:Set V)ᶜ)
  let v0 : ↥(({w}:Set V)ᶜ) := ⟨v,by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hwv.ne.symm⟩
  have hv : v∈q0.support := by
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨v0,hcover v0,rfl⟩
  refine ⟨insertBacktrack q0 hv hwv.symm,?_,?_⟩
  · intro x
    apply (insertBacktrack_support q0 hv hwv.symm x).mpr
    by_cases hx : x=w
    · exact Or.inr hx
    · left
      rw [Walk.support_map]
      let x0 : ↥(({w}:Set V)ᶜ) := ⟨x,by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hx⟩
      exact List.mem_map.mpr ⟨x0,hcover x0,rfl⟩
  · intro d
    rw [insertBacktrack_dart_count]
    have hne : (⟨(w,v),hwv⟩:G.Dart)≠⟨(v,w),hwv.symm⟩ := by
      intro he
      exact hwv.ne (congrArg (fun a : G.Dart => a.fst) he)
    rcases leaf_dart_cases hwv hunique d with hd | hd | hd
    · subst d
      have hc : q0.darts.count (⟨(w,v),hwv⟩:G.Dart)=0 :=
        mapped_walk_leaf_dart_zero q _ (Or.inl rfl)
      simp [hc,hne]
    · subst d
      have hc : q0.darts.count (⟨(v,w),hwv.symm⟩:G.Dart)=0 :=
        mapped_walk_leaf_dart_zero q _ (Or.inr rfl)
      simp [hc,hne.symm]
    · obtain ⟨e,he⟩ := dart_induced_preimage d hd.1 hd.2
      have hc : q0.darts.count d=1 := by
        rw [←he]
        exact (mapped_walk_dart_count _ q e).trans (hcount e)
      have ho : d≠(⟨(v,w),hwv.symm⟩:G.Dart) := by
        intro he
        exact hd.2 (congrArg (fun a : G.Dart => a.snd) he)
      have hb : d≠(⟨(w,v),hwv⟩:G.Dart) := by
        intro he
        exact hd.1 (congrArg (fun a : G.Dart => a.fst) he)
      simp only [hc,ite_eq_right ho,ite_eq_right hb,add_zero]

end WP.V5.CoefficientsVolume.GraphCycleLowCount
