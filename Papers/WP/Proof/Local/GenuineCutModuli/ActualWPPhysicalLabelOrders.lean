import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPFiniteCoefficientAllocation

/-! The increasing order read directly on the actual finite
label subsets agrees with the finite enumeration used by the
model after removing the distinguished original label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Finset Function
open scoped BigOperators

namespace WP.V5.GenuineChildCut.Logistic

variable {n : ℕ}

/-- The original inherited labels away from the distinguished
label have their full remaining coordinate count. -/
theorem physical_root_complement_card (i : Fin (n + 1)) :
    ({i}ᶜ : Finset (Fin (n + 1))).card = n := by
  rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  omega

/-- Enumerating the original labels other than the distinguished one
in increasing order is exactly the standard coordinate deletion. -/
theorem physical_root_complement_order (i : Fin (n + 1)) :
    ({i}ᶜ : Finset (Fin (n + 1))).orderEmbOfFin (physical_root_complement_card i) =
      Fin.succAboveOrderEmb i := by
  apply OrderEmbedding.eq_of_range_eq
  rw [Finset.range_orderEmbOfFin]
  ext j
  constructor
  · intro hj
    have h : j ≠ i := by simpa using hj
    obtain ⟨a, ha⟩ := (finSuccAboveEquiv i).surjective ⟨j, h⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨k, rfl⟩
    exact Finset.mem_compl.mpr (fun h => i.succAbove_ne k (Finset.mem_singleton.mp h))

/-- A label subset mapped through the increasing retained coordinate
embedding inherits the same increasing enumeration. -/
theorem physical_subset_order_map {m : ℕ} (S : Finset (Fin n)) (e : Fin n ↪o Fin m) :
    (S.map e.toEmbedding).orderEmbOfFin (Finset.card_map e.toEmbedding) =
      (S.orderEmbOfFin rfl).trans e := by
  apply OrderEmbedding.eq_of_range_eq
  rw [Finset.range_orderEmbOfFin]
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    have ha' : a ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact ha
    obtain ⟨b, rfl⟩ := ha'
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact Finset.mem_map.mpr ⟨_, S.orderEmbOfFin_mem rfl b, rfl⟩

/-- Composition of the two exact coordinate deletions receives all
the original labels other than the distinguished one and its merger. -/
theorem physical_merger_label_set (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ({j}ᶜ : Finset (Fin (n + 1))).map (Fin.succAboveOrderEmb i).toEmbedding =
      ({i, i.succAbove j}ᶜ : Finset (Fin (n + 2))) := by
  ext k
  constructor
  · intro hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hk
    have hu' : u ≠ j := by simpa using hu
    have hi : i.succAbove u ≠ i := i.succAbove_ne u
    have hj : i.succAbove u ≠ i.succAbove j := (Fin.succAboveOrderEmb i).injective.ne hu'
    simpa using And.intro hi hj
  · intro hk
    have hk' : k ≠ i ∧ k ≠ i.succAbove j := by simpa using hk
    obtain ⟨u, hu⟩ := (finSuccAboveEquiv i).surjective ⟨k, hk'.1⟩
    have hRead : i.succAbove u = k := congrArg Subtype.val hu
    have hNe : u ≠ j := fun he => hk'.2 (hRead.symm.trans (congrArg i.succAbove he))
    exact Finset.mem_map.mpr ⟨u, by simpa using hNe, hRead⟩

/-- The opposing side of the exact original split is the image of
the complementary subset before reinserting the root label. -/
theorem physical_split_complement_map (i : Fin (n + 1)) (S : Finset (Fin n)) :
    (Sᶜ).map (Fin.succAboveOrderEmb i).toEmbedding =
      Finset.univ \ insert i (S.map (Fin.succAboveOrderEmb i).toEmbedding) := by
  ext k
  constructor
  · intro hk
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hk
    have hu' : u ∉ S := by simpa using hu
    have hS : i.succAbove u ∉ S.map (Fin.succAboveOrderEmb i).toEmbedding := by
      intro h
      obtain ⟨v, hv, he⟩ := Finset.mem_map.mp h
      exact hu' ((Fin.succAboveOrderEmb i).injective he ▸ hv)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_insert.mp h).elim (i.succAbove_ne u) hS⟩
  · intro hk
    have hk' : k ≠ i ∧ k ∉ S.map (Fin.succAboveOrderEmb i).toEmbedding := by
      simpa using hk
    obtain ⟨u, hu⟩ := (finSuccAboveEquiv i).surjective ⟨k, hk'.1⟩
    have hRead : i.succAbove u = k := congrArg Subtype.val hu
    have hNe : u ∉ S := fun he => hk'.2 (Finset.mem_map.mpr ⟨u, he, hRead⟩)
    exact Finset.mem_map.mpr ⟨u, by simpa using hNe, hRead⟩

/-- The actual split subsets avoiding the distinguished label
are exactly all subsets of the remaining original labels. -/
def physical_split_subset_equiv (i : Fin (n + 1)) :
    Finset (Fin n) ≃ {S : Finset (Fin (n + 1)) // i ∉ S} :=
  let e := Fin.succAboveOrderEmb i
  { toFun := fun S => ⟨S.map e.toEmbedding, fun hi => by
      obtain ⟨j, _, h⟩ := Finset.mem_map.mp hi
      exact i.succAbove_ne j h⟩
    invFun := fun S => Finset.univ.filter (fun j => e j ∈ S.val)
    left_inv := by
      intro S
      ext j
      change j ∈ Finset.univ.filter (fun u => e u ∈ S.map e.toEmbedding) ↔ j ∈ S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.mem_map' e.toEmbedding
    right_inv := by
      intro S
      apply Subtype.ext
      ext j
      constructor
      · intro hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
        exact (Finset.mem_filter.mp hk).2
      · intro hj
        have hNe : j ≠ i := fun h => S.property (h ▸ hj)
        obtain ⟨k, hk⟩ := (finSuccAboveEquiv i).surjective ⟨j, hNe⟩
        have hRead : e k = j := congrArg Subtype.val hk
        refine Finset.mem_map.mpr ⟨k, ?_, hRead⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRead.symm ▸ hj⟩ }

end WP.V5.GenuineChildCut.Logistic
