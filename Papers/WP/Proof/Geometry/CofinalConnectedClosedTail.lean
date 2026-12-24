module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-! A closed cylindrical end with compact remainder has arbitrarily large
compact subsets with connected complement. -/

@[expose] public section

open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A closed collar with a compact connected cross-section supplies
cofinal compact truncations with preconnected exterior. -/
theorem closed_tail_cofinal_preconnected_complement [CompactSpace Z] [ConnectedSpace Z]
    (J K₀ : Set X) (hJ : IsClosed J) (hK₀ : IsCompact K₀) (hCover : K₀ ∪ J = univ)
    (e : J ≃ₜ Ici (0 : ℝ) × Z) (K : Set X) (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ IsPreconnected Lᶜ := by
  let q : J → ℝ := fun z => (e z).1.val
  have hq : Continuous q := continuous_subtype_val.comp (continuous_fst.comp e.continuous)
  have hKJ : IsCompact ((Subtype.val : J → X) ⁻¹' (K ∪ K₀)) :=
    hJ.isClosedEmbedding_subtypeVal.isCompact_preimage (hK.union hK₀)
  obtain ⟨b, hb⟩ := (hKJ.image hq).bddAbove
  let R := max 0 b
  have hR : 0 ≤ R := le_max_left _ _
  have hBound (z : J) (hz : z.val ∈ K ∪ K₀) : q z ≤ R :=
    (hb ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  let A : Set (Ici (0 : ℝ)) := {t | t.val ≤ R}
  have hA : IsCompact A := by
    have hE : A = (Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Icc (0 : ℝ) R := by
      ext t
      exact ⟨fun h => ⟨t.property, h⟩, fun h => h.2⟩
    rw [hE]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  let T : Set X := (fun w => (e.symm w).val) '' (A ×ˢ (univ : Set Z))
  have hT : IsCompact T :=
    (hA.prod isCompact_univ).image (continuous_subtype_val.comp e.symm.continuous)
  have hMem (z : J) : z.val ∈ T ↔ q z ≤ R := by
    constructor
    · rintro ⟨w, hw, he⟩
      have hW : e.symm w = z := Subtype.ext he
      have h1 : w = e z := by rw [← hW, e.apply_symm_apply]
      change (e z).1.val ≤ R
      rw [← h1]
      exact hw.1
    · exact fun h => ⟨e z, ⟨h, mem_univ _⟩, congrArg Subtype.val (e.symm_apply_apply z)⟩
  let L := K₀ ∪ T
  have hSub : K ⊆ L := by
    intro x hx
    have h : x ∈ K₀ ∪ J := hCover.symm ▸ mem_univ x
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ((hMem ⟨x, h⟩).mpr (hBound ⟨x, h⟩ (Or.inl hx)))
  let U : Set (Ici (0 : ℝ)) := {t | R < t.val}
  have hU : IsPreconnected U := by
    let g : Ioi R → Ici (0 : ℝ) := fun t => ⟨t.val, hR.trans t.property.le⟩
    have hg : Continuous g := continuous_subtype_val.subtype_mk _
    have he : range g = U := by
      ext t
      constructor
      · rintro ⟨a, rfl⟩
        exact a.property
      · intro ht
        exact ⟨⟨t.val, ht⟩, Subtype.ext rfl⟩
    rw [← he]
    let : PreconnectedSpace (Ioi R) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
    exact isPreconnected_range hg
  have he : Lᶜ = (fun w => (e.symm w).val) '' (U ×ˢ (univ : Set Z)) := by
    ext y
    constructor
    · intro hy
      have h : y ∈ K₀ ∪ J := hCover.symm ▸ mem_univ y
      have hyJ : y ∈ J := h.resolve_left (fun hy₀ => hy (Or.inl hy₀))
      let z : J := ⟨y, hyJ⟩
      have hz : R < q z := lt_of_not_ge (fun hz => hy (Or.inr ((hMem z).mpr hz)))
      exact ⟨e z, ⟨hz, mem_univ _⟩, congrArg Subtype.val (e.symm_apply_apply z)⟩
    · rintro ⟨w, hw, rfl⟩
      let z := e.symm w
      have hz : R < q z := by
        change R < (e (e.symm w)).1.val
        rw [e.apply_symm_apply]
        exact hw.1
      rintro (h₀ | h₁)
      · exact hz.not_ge (hBound z (Or.inr h₀))
      · exact hz.not_ge ((hMem z).mp h₁)
  refine ⟨L, hK₀.union hT, hSub, ?_⟩
  rw [he]
  exact (hU.prod isPreconnected_univ).image _
    (continuous_subtype_val.comp e.symm.continuous).continuousOn

/-- Two disjoint open divergent parts of a compact complement are already
incompatible with a cofinal connected-complement exhaustion. -/
theorem not_separated_divergence_of_cofinal_preconnected_complement
    (U : Fin 3 → Set X) (hOpen : ∀ i, IsOpen (U i))
    (hD : Pairwise fun i j => Disjoint (U i) (U j))
    (hCompact : IsCompact (⋃ i, U i)ᶜ)
    (hEscape : ∀ (i : Fin 3) (K : Set X), IsCompact K → ∃ p ∈ U i, p ∉ K)
    (hCofinal : ∀ K : Set X, IsCompact K → ∃ L : Set X,
      IsCompact L ∧ K ⊆ L ∧ IsPreconnected Lᶜ) : False := by
  obtain ⟨L, hL, hSub, hConn⟩ := hCofinal _ hCompact
  obtain ⟨a, ha, haL⟩ := hEscape 0 L hL
  obtain ⟨b, hb, hbL⟩ := hEscape 1 L hL
  let V := U 1 ∪ U 2
  have hV : IsOpen V := (hOpen 1).union (hOpen 2)
  have hCover : Lᶜ ⊆ U 0 ∪ V := by
    intro z hz
    have he : z ∈ ⋃ i, U i := by
      by_contra hn
      exact hz (hSub hn)
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hDV : Disjoint (U 0) V :=
    (hD (by decide : (0 : Fin 3) ≠ 1)).union_right (hD (by decide : (0 : Fin 3) ≠ 2))
  rcases hConn.subset_or_subset (hOpen 0) hV hDV hCover with h | h
  · exact Set.disjoint_left.mp (hD (by decide : (0 : Fin 3) ≠ 1)) (h hbL) hb
  · exact Set.disjoint_left.mp hDV ha (h haL)

end WP.Geometry.HyperbolicModel.ConvexDomain
