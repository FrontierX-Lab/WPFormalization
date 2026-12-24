import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootInclusion
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootGluing
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNonrootEdgeLabels

/-! The vertex map of restriction agrees with the actual geometric
inclusion on cuts whose rooted tree has at least two original cuffs. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.RandomGeometry.PlanarCut

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {A : AmbientRealization H} {T : MulticurveTopology.{u, v, w, z} G H}
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} {f : Fin r → H.Primitive g n X}
  {γ : H.Primitive g n X} {o : T.Orbit g n r} {p : T.Orbit g n (r + 1)}
  {ho : T.orbitMem o X f} {hp : T.orbitMem p X (Fin.cons γ f)}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

local notation "D" => T.cut p
local notation "E" => T.cut o

theorem qPruning_succEmb_missing_zero (j : Fin (r + 1)) :
    j ∉ Set.range (Fin.succEmb r) ↔ j = 0 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact ⟨fun _ => rfl, fun _ ⟨i, hi⟩ => Fin.succ_ne_zero i hi⟩
  · simp [Fin.succ_ne_zero]

/-- Each retained labelled edge fixes the unordered pair of its endpoints.
For two or more retained cuffs this determines every component label. -/
theorem pruningRefinementParent_eq_gluing_of_two_edges
    (R : (D).Gluing (Fin.succEmb r) E) (hr : 2 ≤ r)
    (hcuts : ∀ i, ∃ U, (E).IsSide i U) (c : Fin (E).components)
    (hc : pruningTrace A (Fin.cons γ f) 0 ⊆ pruningPieceInterior (Cuts.cut o X f ho) c) :
    ∀ a, pruningRefinementParent (ho := ho) (hp := hp) AC Cuts a = R.vertexMap a := by
  let parent := pruningRefinementParent (ho := ho) (hp := hp) AC Cuts
  have he := pruning_extra_edge_physical_parent (ho := ho) (hp := hp) AC Cuts c hc
  obtain ⟨σ, hσ⟩ := qPruning_single_gluing_factor R 0 qPruning_succEmb_missing_zero parent
    ((he 0).trans (he 1).symm)
  have hlabel (i : Fin r) (s : Fin 2) :
      ∃ j : Fin 2, σ ((E).edgeVertex (i, j)) = (E).edgeVertex (i, s) := by
    obtain ⟨j, hj⟩ := pruning_retained_edge_physical_parent (ho := ho) (hp := hp) AC Cuts i s
    change parent ((D).edgeVertex (i.succ, j)) = _ at hj
    rw [hσ] at hj
    refine ⟨if R.flip i then j.rev else j, ?_⟩
    rw [R.edge_eq]
    cases R.flip i <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Fin.rev_rev] <;>
      exact hj
  have hid := qPruning_map_eq_of_retained_edge_labels E (T.cut_connected o) hcuts hr σ
  specialize hid (fun i => by
    obtain ⟨j, hj⟩ := hlabel i 0
    obtain ⟨k, hk⟩ := hlabel i 1
    have hn := endpoints_ne E hcuts i
    fin_cases j <;> fin_cases k
    · exact (hn (hj.symm.trans hk)).elim
    · exact Or.inl ⟨hj, hk⟩
    · exact Or.inr ⟨hk, hj⟩
    · exact (hn (hj.symm.trans hk)).elim)
  exact fun a => (hσ a).trans (hid _)

end WP.V5.EndpointCuts
