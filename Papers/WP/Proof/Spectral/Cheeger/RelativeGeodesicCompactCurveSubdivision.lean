import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact

/-! First steps of direct compact one-dimensional curve assembly by a finite
subdivision of the original space. There is no global defining function. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter _root_.Topology

/-- A compact space with neighborhoods parametrized by intervals has only
finitely many connected components. -/
theorem finite_connectedComponents_of_open_real_charts
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hLocal : ∀ x : X, ∃ e : ℝ → X, IsOpenEmbedding e ∧ e 0 = x) :
    Finite (ConnectedComponents X) := by
  have hOpen (x : X) : IsOpen (connectedComponent x) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨e, he, hPoint⟩ := hLocal y
    have hyR : y ∈ range e := hPoint ▸ mem_range_self (0 : ℝ)
    have hSub := (isPreconnected_range he.continuous).subset_connectedComponent hyR
    have hEq : connectedComponent y = connectedComponent x := (connectedComponent_eq hy).symm
    exact Filter.mem_of_superset (he.isOpen_range.mem_nhds hyR) (hEq ▸ hSub)
  let : DiscreteTopology (ConnectedComponents X) := discreteTopology_iff_isOpen_singleton.mpr (by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simpa [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton] using hOpen x)
  exact finite_of_compact_of_discrete

/-- Finitely many interval endpoints suffice to puncture a compact space
with local open real coordinates. After removing them, each connected
component is trapped in a single original interval chart. -/
theorem compact_real_chart_space_finite_puncture_subdivision
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (hLocal : ∀ x : X, ∃ e : ℝ → X, IsOpenEmbedding e ∧ e 0 = x) :
    ∃ (J : Finset X) (e : J → ℝ → X) (S : Set X), S.Finite ∧
      (∀ j, IsOpenEmbedding (e j) ∧ ((e j) ⁻¹' S).Finite) ∧
      (⋃ j : J, e j '' Ioo (-1 : ℝ) 1) = univ ∧
      (∀ j, frontier (e j '' Ioo (-1 : ℝ) 1) ⊆ S) ∧
      ∀ x : (Sᶜ : Set X), ∃ j : J, connectedComponent x ⊆
        (Subtype.val : (Sᶜ : Set X) → X) ⁻¹' (e j '' Ioo (-1 : ℝ) 1) := by
  classical
  choose a ha hCenter using hLocal
  let U (x : X) := a x '' Ioo (-1 : ℝ) 1
  have hU (x : X) : IsOpen (U x) := (ha x).isOpenMap _ isOpen_Ioo
  have hxU (x : X) : x ∈ U x := ⟨0, by norm_num, hCenter x⟩
  obtain ⟨J, hCover⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  let e (j : J) := a j.val
  let S := ⋃ j : J, ({e j (-1), e j 1} : Set X)
  have hS : S.Finite := Set.finite_iUnion (fun _ => (finite_singleton _).insert _)
  have hCover' : (⋃ j : J, e j '' Ioo (-1 : ℝ) 1) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hCover (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  have hFront (j : J) : frontier (e j '' Ioo (-1 : ℝ) 1) ⊆ S := by
    have hSub : closure (e j '' Ioo (-1 : ℝ) 1) ⊆ e j '' Icc (-1 : ℝ) 1 :=
      closure_minimal (image_mono Ioo_subset_Icc_self)
        (isCompact_Icc.image (ha j.val).continuous).isClosed
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hSub hy.1
    have hNot : t ∉ Ioo (-1 : ℝ) 1 :=
      fun h => hy.2 ((hU j.val).interior_eq.symm ▸ mem_image_of_mem _ h)
    rcases lt_or_eq_of_le ht.1 with hl | hl
    · rcases lt_or_eq_of_le ht.2 with hr | hr
      · exact False.elim (hNot ⟨hl, hr⟩)
      · exact mem_iUnion.mpr ⟨j, mem_insert_iff.mpr
          (Or.inr (mem_singleton_iff.mpr (congrArg (e j) hr)))⟩
    · exact mem_iUnion.mpr ⟨j, mem_insert_iff.mpr (Or.inl (congrArg (e j) hl.symm))⟩
  refine ⟨J, e, S, hS, fun j => ⟨ha j.val, hS.preimage (ha j.val).injective.injOn⟩,
    hCover', hFront, ?_⟩
  intro x
  have hxCover : x.val ∈ (⋃ j : J, e j '' Ioo (-1 : ℝ) 1) := by rw [hCover']; trivial
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxCover
  let V := e j '' Ioo (-1 : ℝ) 1
  have hV : IsOpen V := hU j.val
  let P : (Sᶜ : Set X) → X := Subtype.val
  have hClEq : P ⁻¹' closure V = P ⁻¹' V := by
    ext y
    constructor
    · intro hy
      by_contra h
      have hf : y.val ∈ frontier V := ⟨hy, hV.interior_eq.symm ▸ h⟩
      exact y.property ((hFront j) hf)
    · intro hy
      exact subset_closure hy
  have hClopen : IsClopen (P ⁻¹' V) :=
    ⟨hClEq ▸ isClosed_closure.preimage continuous_subtype_val, hV.preimage continuous_subtype_val⟩
  exact ⟨j, isPreconnected_connectedComponent.subset_isClopen hClopen
    ⟨x, mem_connectedComponent, hj⟩⟩

end WP.Spectral.RelativeGeodesic
