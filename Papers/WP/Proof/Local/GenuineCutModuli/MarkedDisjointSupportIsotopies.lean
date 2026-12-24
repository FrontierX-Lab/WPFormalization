import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskPermutation

/-! Supported families on pairwise disjoint original disks can be
composed while retaining joint continuity in both directions. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set Function
open scoped unitInterval

namespace WP.Topology.RelativeHomeomorphGerm

/-- A finite family of disjoint supported isotopies glues at each time,
preserving the specified map on each disk and the identity outside. -/
theorem exists_family_matching_disjoint_supports {X T ι : Type*}
    [TopologicalSpace X] [TopologicalSpace T] [Finite ι]
    (A : ι → Set X) (H : ι → T → X ≃ₜ X)
    (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hFix : ∀ i t, EqOn (H i t) id (A i)ᶜ)
    (hH : ∀ i, Continuous (fun p : T × X => H i p.1 p.2))
    (hHi : ∀ i, Continuous (fun p : T × X => (H i p.1).symm p.2)) :
    ∃ F : T → X ≃ₜ X, Continuous (fun p : T × X => F p.1 p.2) ∧
      Continuous (fun p : T × X => (F p.1).symm p.2) ∧
      (∀ t, EqOn (F t) id (⋃ i, A i)ᶜ) ∧ ∀ i t, EqOn (F t) (H i t) (A i) := by
  classical
  let _ := Fintype.ofFinite ι
  let F (L : List ι) (t : T) := L.foldr (fun i f => f.trans (H i t)) (Homeomorph.refl X)
  have hC (L : List ι) : Continuous (fun p : T × X => F L p.1 p.2) := by
    induction L with
    | nil => exact continuous_snd
    | cons i L ih => exact (hH i).comp (continuous_fst.prodMk ih)
  have hCi (L : List ι) : Continuous (fun p : T × X => (F L p.1).symm p.2) := by
    induction L with
    | nil => exact continuous_snd
    | cons i L ih => exact ih.comp (continuous_fst.prodMk (hHi i))
  have hPres (i : ι) (t : T) {x : X} (hx : x ∈ A i) : H i t x ∈ A i := by
    by_contra hn
    have h := (H i t).injective (hFix i t hn)
    exact hn (h.symm ▸ hx)
  have hOut (L : List ι) (t : T) (x : X) (hx : ∀ i ∈ L, x ∉ A i) : F L t x = x := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      change H j t (F L t x) = x
      rw [ih (fun i hi => hx i (List.mem_cons_of_mem j hi))]
      exact hFix j t (hx j (List.mem_cons_self))
  have hOn (L : List ι) (hL : L.Nodup) (i : ι) (hi : i ∈ L) (t : T) {x : X} (hx : x ∈ A i) :
      F L t x = H i t x := by
    induction L with
    | nil => simp at hi
    | cons j L ih =>
      change H j t (F L t x) = H i t x
      obtain ⟨hj,hN⟩ := List.nodup_cons.mp hL
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hOut L t x]
        intro k hk h
        have hNe : i ≠ k := fun he => hj (by simpa only [he] using hk)
        exact Set.disjoint_left.mp (hA hNe) hx h
      · rw [ih hN hi]
        have hNe : j ≠ i := fun he => hj (by simpa only [he] using hi)
        exact hFix j t (fun hz => Set.disjoint_left.mp (hA hNe) hz (hPres i t hx))
  let L : List ι := Finset.univ.toList
  have hL : L.Nodup := Finset.nodup_toList _
  have hMem (i : ι) : i ∈ L := Finset.mem_toList.mpr (Finset.mem_univ i)
  exact ⟨F L,hC L,hCi L,fun t x hx => hOut L t x (fun i _ hi => hx (mem_iUnion.mpr ⟨i,hi⟩)),
    fun i t x hx => hOn L hL i (hMem i) t hx⟩

end WP.Topology.RelativeHomeomorphGerm
