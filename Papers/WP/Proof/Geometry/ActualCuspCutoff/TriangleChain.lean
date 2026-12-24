import Papers.WP.Proof.Geometry.ActualCuspCutoff.TriangleAssembly

/-! A connected path through a finite closed triangulation stays in a
connected union of the faces it meets, with an explicit graph radius. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set SimpleGraph
open scoped Classical

namespace WP.V5.Spectral.PlanarCutoffs

variable {X V I : Type*} [TopologicalSpace X] [Fintype I]

/-- Every vertex of a face meeting the path lies within three times the
number of contacted faces of any assigned vertex of a root face. The
cover, triangle incidence, and connected path are genuine data. -/
theorem graph_radius_of_connected_face_chain
    (G : SimpleGraph V) (face : I → Set X) (verts : I → Fin 3 → V)
    (hClosed : ∀ i, IsClosed (face i))
    (hAdj : ∀ i a b, a ≠ b → G.Adj (verts i a) (verts i b))
    (hMeet : ∀ i j, (face i ∩ face j).Nonempty → ∃ a b, verts i a = verts j b)
    (S : Set X) (hS : IsPreconnected S) (hCover : S ⊆ ⋃ i, face i)
    (i₀ : I) (hi₀ : (S ∩ face i₀).Nonempty) (j₀ : Fin 3) :
    let A := (Finset.univ : Finset I).filter (fun i => (S ∩ face i).Nonempty)
    ∀ i ∈ A, ∀ j : Fin 3, G.edist (verts i₀ j₀) (verts i j) ≤ 3*A.card := by
  let A := (Finset.univ : Finset I).filter (fun i => (S ∩ face i).Nonempty)
  let W := A.biUnion (fun i => (Finset.univ : Finset (Fin 3)).image (verts i))
  have hV (i : I) (hi : i ∈ A) (j : Fin 3) : verts i j ∈ W :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hW : W.card ≤ 3*A.card := by
    calc
      _ ≤ ∑ i ∈ A, ((Finset.univ : Finset (Fin 3)).image (verts i)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ A, 3 := Finset.sum_le_sum fun i _ =>
        Finset.card_image_le.trans (by simp)
      _ = _ := by simp [Nat.mul_comm]
  let H := G.induce (W : Set V)
  let v (i : I) (hi : i ∈ A) (j : Fin 3) : (W : Set V) := ⟨verts i j,hV i hi j⟩
  have hA₀ : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi₀⟩
  let root := v i₀ hA₀ j₀
  have hFace {i : I} (hi : i ∈ A) (a b : Fin 3) : H.Reachable (v i hi a) (v i hi b) := by
    by_cases hab : a = b
    · subst b
      exact Reachable.refl _
    · exact (show H.Adj (v i hi a) (v i hi b) from hAdj i a b hab).reachable
  let Good (i : I) := ∀ hi : i ∈ A, H.Reachable root (v i hi 0)
  have hGood₀ : Good i₀ := fun _ => hFace hA₀ j₀ 0
  have hprop {i k : I} (hi : i ∈ A) (hk : k ∈ A)
      (hik : (face i ∩ face k).Nonempty) (hg : Good i) : Good k := by
    obtain ⟨a,b,hab⟩ := hMeet i k hik
    have hv : v i hi a = v k hk b := Subtype.ext hab
    let h := (hg hi).trans (hFace hi 0 a)
    rw [hv] at h
    exact fun _ => h.trans (hFace hk b 0)
  let U := A.filter Good
  let B := A.filter (fun i => ¬ Good i)
  let U₀ := ⋃ i ∈ U, face i
  let B₀ := ⋃ i ∈ B, face i
  have hSub : S ⊆ U₀ ∪ B₀ := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
    have hA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hi⟩
    by_cases hG : Good i
    · exact Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hA,hG⟩,hi⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hA,hG⟩,hi⟩⟩)
  have hDis : S ∩ (U₀ ∩ B₀) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2.1
    obtain ⟨hu,hi⟩ := mem_iUnion.mp hi
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx.2.2
    obtain ⟨hb,hk⟩ := mem_iUnion.mp hk
    have hi' := Finset.mem_filter.mp hu
    have hk' := Finset.mem_filter.mp hb
    exact hk'.2 (hprop hi'.1 hk'.1 ⟨x,hi,hk⟩ hi'.2)
  have hAll : S ⊆ U₀ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS U₀ B₀
      (isClosed_biUnion_finset fun i _ => hClosed i)
      (isClosed_biUnion_finset fun i _ => hClosed i) hSub hDis with h | h
    · exact h
    · exfalso
      obtain ⟨x,hx,hxi⟩ := hi₀
      have hxU : x ∈ U₀ := mem_iUnion.mpr
        ⟨i₀,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hA₀,hGood₀⟩,hxi⟩⟩
      have hw : x ∈ S ∩ (U₀ ∩ B₀) := ⟨hx,hxU,h hx⟩
      rw [hDis] at hw
      exact hw
  dsimp only
  intro i hi j
  obtain ⟨x,hx,hxi⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hAll hx)
  obtain ⟨hkU,hxk⟩ := mem_iUnion.mp hk
  have hk' := Finset.mem_filter.mp hkU
  have hg : Good i := hprop hk'.1 hi ⟨x,hxk,hxi⟩ hk'.2
  have hReach := (hg hi).trans (hFace hi 0 j)
  refine hReach.elim fun walk => ?_
  let p := walk.toPath
  let incl : H →g G := ⟨Subtype.val,fun h => h⟩
  have hlen : p.val.length < W.card := by
    simpa only [Finset.coe_sort_coe,Fintype.card_coe] using p.property.length_lt
  apply (G.edist_le (p.val.map incl)).trans
  rw [Walk.length_map]
  exact_mod_cast hlen.le.trans hW

end WP.V5.Spectral.PlanarCutoffs
