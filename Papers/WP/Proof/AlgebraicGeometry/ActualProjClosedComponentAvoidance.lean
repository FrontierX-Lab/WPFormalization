import Papers.WP.Proof.AlgebraicGeometry.ActualProjFinitePointAvoidance
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-! The closed complement of a good open can be met properly by a
homogeneous cut on the original projective scheme. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe u v

/-- A closed subspace containing no whole irreducible component has
dimension strictly less than an upper bound for the ambient dimension. -/
theorem actualClosedSubspace_dimension_lt_of_noComponent
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S)
    {n : ℕ} (hDim : topologicalKrullDim X ≤ n)
    (hProper : ∀ Z ∈ irreducibleComponents X, ¬ Z ⊆ S) : topologicalKrullDim S < n := by
  apply Order.krullDim_lt_coe_iff.mpr
  intro p
  let f : S → X := Subtype.val
  have hf : IsClosedEmbedding f := hS.isClosedEmbedding_subtypeVal
  let q := p.map (IrreducibleCloseds.map f hf.continuous)
    (IrreducibleCloseds.map_strictMono_of_isInducing hf.isInducing)
  have hLast : (q.last : Set X) ⊆ S := by
    dsimp only [q]
    rw [LTSeries.last_map, IrreducibleCloseds.coe_map,
      (hf.isClosedMap _ p.last.isClosed).closure_eq]
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  obtain ⟨Z, hZ, hqZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (q.last : Set X) q.last.isIrreducible
  let W : IrreducibleCloseds X := ⟨Z, hZ.1, isClosed_of_mem_irreducibleComponents Z hZ⟩
  have hl : q.last < W := by
    refine lt_of_le_of_ne hqZ ?_
    intro hEqual
    have hSets : (q.last : Set X) = Z :=
      congrArg (fun T : IrreducibleCloseds X => (T : Set X)) hEqual
    exact hProper Z hZ (hSets ▸ hLast)
  have hb := (Order.LTSeries.length_le_krullDim (q.snoc W hl)).trans hDim
  have hb' : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    simpa only [RelSeries.snoc_length, LTSeries.map_length, q] using hb
  exact Nat.lt_of_succ_le (by exact_mod_cast hb')

/-- One positive-degree homogeneous element is nonvanishing at each
generic point of the prescribed closed subspace of the original Proj. -/
theorem exists_actualProj_closedComponents_avoidance
    {K : Type u} [Field K] [Infinite K] {A : Type v} [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    [NoetherianSpace (Proj 𝒜)] {C : Set (Proj 𝒜)} (hC : IsClosed C) :
    ∃ (d : ℕ) (_ : 0 < d) (f : 𝒜 d), ∀ Z ∈ irreducibleComponents C,
      ((Subtype.val '' Z) ∩ (Proj.basicOpen 𝒜 (f : A) : Set (Proj 𝒜))).Nonempty := by
  let : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  let : Finite (irreducibleComponents C) :=
    Set.finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let p (Z : irreducibleComponents C) : Proj 𝒜 := (genericPoints.ofComponent Z).1.1
  obtain ⟨d, hd, f, hf⟩ := exists_actualProj_positive_homogeneous_avoidance 𝒜 p
  refine ⟨d, hd, f, fun Z hZ => ?_⟩
  let D : irreducibleComponents C := ⟨Z, hZ⟩
  have hη := (genericPoints.isGenericPoint_ofComponent D).mem
  exact ⟨p D, ⟨⟨(genericPoints.ofComponent D).1, hη, rfl⟩, hf D⟩⟩

/-- The part of the bad closed subspace remaining after one homogeneous
cut has strictly smaller Krull dimension than its supplied upper bound. -/
theorem exists_actualProj_cut_decreases_closedDimension
    {K : Type u} [Field K] [Infinite K] {A : Type v} [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    [NoetherianSpace (Proj 𝒜)] {C : Set (Proj 𝒜)} (hC : IsClosed C)
    {n : ℕ} (hDim : topologicalKrullDim C ≤ n) :
    ∃ (d : ℕ) (_ : 0 < d) (f : 𝒜 d),
      topologicalKrullDim {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (f : A)} < n := by
  obtain ⟨d, hd, f, hf⟩ := exists_actualProj_closedComponents_avoidance 𝒜 hC
  refine ⟨d, hd, f, actualClosedSubspace_dimension_lt_of_noComponent ?_ hDim ?_⟩
  · exact (Proj.basicOpen 𝒜 (f : A)).isOpen.isClosed_compl.preimage continuous_subtype_val
  · intro Z hZ hIncl
    obtain ⟨_, ⟨x, hx, rfl⟩, hxOpen⟩ := hf Z hZ
    exact hIncl hx hxOpen

/-- At most `n + 1` actual positive-degree homogeneous cuts have common
zero support disjoint from a closed subspace of dimension at most `n`. -/
theorem exists_actualProj_homogeneousCuts_avoiding_closed
    {K : Type u} [Field K] [Infinite K] {A : Type v} [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    [NoetherianSpace (Proj 𝒜)] {C : Set (Proj 𝒜)} (hC : IsClosed C)
    {n : ℕ} (hDim : topologicalKrullDim C ≤ n) :
    ∃ L : List A, L.length ≤ n + 1 ∧
      (∀ f ∈ L, ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) ∧
      ∀ x ∈ C, ∃ f ∈ L, x ∈ Proj.basicOpen 𝒜 f := by
  classical
  induction n generalizing C with
  | zero =>
    obtain ⟨d, hd, f, hDrop⟩ := exists_actualProj_cut_decreases_closedDimension 𝒜 hC hDim
    refine ⟨[f], by simp, ?_, ?_⟩
    · intro g hg
      have he : g = (f : A) := List.mem_singleton.mp hg
      exact ⟨d, hd, he.symm ▸ f.2⟩
    · intro x hx
      refine ⟨f, by simp, ?_⟩
      by_contra h
      let S := {z : C | (z : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (f : A)}
      let y : S := ⟨⟨x, hx⟩, h⟩
      let T : IrreducibleCloseds S :=
        ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
      let p : LTSeries (IrreducibleCloseds S) := RelSeries.singleton _ T
      have hlt := Order.krullDim_lt_coe_iff.mp hDrop p
      exact (Nat.lt_irrefl 0) hlt
  | succ n ih =>
    obtain ⟨d, hd, f, hDrop⟩ := exists_actualProj_cut_decreases_closedDimension 𝒜 hC hDim
    let U := Proj.basicOpen 𝒜 (f : A)
    let D := C ∩ (U : Set (Proj 𝒜))ᶜ
    let S := {z : C | (z : Proj 𝒜) ∉ U}
    let e (x : D) : S := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    let j : S → C := Subtype.val
    let k : C → Proj 𝒜 := Subtype.val
    have hj : IsInducing j := IsInducing.subtypeVal
    have hk : IsInducing k := IsInducing.subtypeVal
    have hComp : IsInducing ((k ∘ j) ∘ e) := IsInducing.subtypeVal
    have he : IsInducing e := ((hk.comp hj).of_comp_iff (f := e)).mp hComp
    have hLt : topologicalKrullDim D < ((n : WithBot ℕ∞) + 1) :=
      lt_of_le_of_lt he.topologicalKrullDim_le (by simpa only [U, S, Nat.cast_succ] using hDrop)
    have hBound : topologicalKrullDim D ≤ n := ENat.WithBot.lt_add_one_iff.mp hLt
    have hD : IsClosed D := hC.inter U.isOpen.isClosed_compl
    obtain ⟨L, hLen, hDeg, hCover⟩ := ih hD hBound
    refine ⟨(f : A) :: L, ?_, ?_, ?_⟩
    · simpa only [List.length_cons, Nat.succ_eq_add_one] using Nat.succ_le_succ hLen
    · intro g hg
      rcases List.mem_cons.mp hg with he | hm
      · exact ⟨d, hd, he.symm ▸ f.2⟩
      · exact hDeg g hm
    · intro x hx
      by_cases h : x ∈ U
      · exact ⟨f, by simp, h⟩
      · obtain ⟨g, hg, hgx⟩ := hCover x ⟨hx, h⟩
        exact ⟨g, List.mem_cons_of_mem _ hg, hgx⟩

end WP.AlgebraicGeometry
