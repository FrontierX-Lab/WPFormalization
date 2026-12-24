import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOuter

/-! A unique first event remains first throughout its connected occurrence interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

variable {J : Type} (E : J → ℝ → ℝ → Prop)

def first (i : J) (s : ℝ) : Prop :=
  ∃ t, E i s t ∧ ∀ j v, E j s v → t ≤ v

def active (i : J) : Prop := ∃ s, first E i s

def region (i : J) := {s | ∃ t, E i s t}

def bounded (W : Set J) (K : Set ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ K ∧ p.2 ≤ T ∧ ∃ i ∈ W, E i p.1 p.2}

structure regular : Prop where
  compact : ∀ W K, IsCompact K → ∀ T, IsCompact (bounded E W K T)
  persists : ∀ i s t, E i s t → ∀ T > t, ∀ᶠ u in 𝓝 s, ∃ v < T, E i u v
  separates : ∀ i j s t, E i s t → E j s t → i ≠ j → ∃ k v, E k s v ∧ v < t

variable {E}

theorem regular.minimal (H : regular E) {W : Set J} {s : ℝ}
    (h : ∃ i ∈ W, s ∈ region E i) :
    ∃ i ∈ W, ∃ t, E i s t ∧ ∀ j ∈ W, ∀ v, E j s v → t ≤ v := by
  obtain ⟨i, hi, T, hT⟩ := h
  have hn : (bounded E W {s} T).Nonempty := ⟨(s, T), rfl, le_rfl, i, hi, hT⟩
  obtain ⟨⟨u, t⟩, ⟨hu, ht, j, hj, hjt⟩, hmin⟩ :=
    (H.compact W {s} isCompact_singleton T).exists_isMinOn hn continuous_snd.continuousOn
  change u = s at hu
  subst u
  refine ⟨j, hj, t, hjt, fun k hk v hv => ?_⟩
  rcases le_total v T with h|h
  · exact hmin (show (s, v) ∈ bounded E W {s} T from ⟨rfl, h, k, hk, hv⟩)
  exact ht.trans h

theorem regular.unique (H : regular E) {i j : J} {s : ℝ}
    (hi : first E i s) (hj : first E j s) : i = j := by
  obtain ⟨t, ht, hmin⟩ := hi
  obtain ⟨v, hv, hmin'⟩ := hj
  have he := le_antisymm (hmin j v hv) (hmin' i t ht)
  subst v
  by_contra hn
  obtain ⟨k, u, hu, hu'⟩ := H.separates i j s t ht hv hn
  exact hu'.not_ge (hmin _ _ hu)

theorem regular.exists_first (H : regular E) {i : J} {s : ℝ} (h : s ∈ region E i) :
    ∃ j, first E j s := by
  obtain ⟨j, _, t, ht, hmin⟩ := H.minimal (W := univ) ⟨i, mem_univ i, h⟩
  exact ⟨j, t, ht, fun k => hmin k (mem_univ k)⟩

theorem regular.isOpen_first (H : regular E) (i : J) : IsOpen {s | first E i s} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨t, ht, hmin⟩
  let W := {j | i ≠ j}
  obtain ⟨T, hT, hW⟩ : ∃ T > t, ∀ j ∈ W, ∀ v, E j s v → T < v := by
    by_cases h : ∃ j ∈ W, s ∈ region E j
    · obtain ⟨j, hj, v, hv, hv'⟩ := H.minimal h
      have hl : t < v := lt_of_le_of_ne (hmin j v hv) (by
        rintro rfl
        obtain ⟨k, u, hu, hu'⟩ := H.separates i j s _ ht hv hj
        exact hu'.not_ge (hmin _ _ hu))
      obtain ⟨T, hT, hT'⟩ := exists_between hl
      exact ⟨T, hT, fun k hk u hu => hT'.trans_le (hv' k hk u hu)⟩
    exact ⟨t + 1, by linarith, fun j hj v hv => (h ⟨j, hj, v, hv⟩).elim⟩
  let K := Icc (s - 1) (s + 1)
  have hK : K ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hn : s ∉ Prod.fst '' bounded E W K T := by
    rintro ⟨⟨u, v⟩, ⟨_, hv, j, hj, hjv⟩, rfl⟩
    exact hv.not_gt (hW j hj v hjv)
  have hc := ((H.compact W K isCompact_Icc T).image continuous_fst).isClosed
  filter_upwards [H.persists i s t ht T hT, hK, hc.isOpen_compl.mem_nhds hn] with u hu huK huW
  obtain ⟨v, hv, hv'⟩ := hu
  obtain ⟨j, hj⟩ := H.exists_first (i := i) (s := u) ⟨v, hv'⟩
  suffices i = j by rwa [this]
  by_contra hij
  obtain ⟨w, hw, hw'⟩ := hj
  exact huW ⟨(u, w), ⟨huK, (hw' _ _ hv').trans hv.le, j, hij, hw⟩, rfl⟩

theorem regular.dominates (H : regular E) {i : J} (hi : active E i)
    (hc : IsPreconnected (region E i)) : region E i ⊆ {s | first E i s} := by
  let V := ⋃ j ≠ i, {s | first E j s}
  have hV : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => H.isOpen_first j
  apply hc.subset_left_of_subset_union (H.isOpen_first i) hV
  · apply Set.disjoint_left.mpr
    intro s hs h
    obtain ⟨j, hn, hj⟩ := mem_iUnion₂.mp h
    exact hn (H.unique hj hs)
  · intro s hs
    obtain ⟨j, hj⟩ := H.exists_first hs
    rcases eq_or_ne j i with rfl|hne
    · exact Or.inl hj
    exact Or.inr (mem_iUnion₂.mpr ⟨j, hne, hj⟩)
  obtain ⟨s, hs⟩ := hi
  exact ⟨s, ⟨hs.choose, hs.choose_spec.1⟩, hs⟩

end WP.Geometry.HyperbolicGaps.Normal
