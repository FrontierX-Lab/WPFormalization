import Papers.WP.Proof.Geometry.SupportingCircularSectors

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.PlanarVertices

namespace WP.Geometry.CircularSectors

/-- An empty cyclic key interval has consecutive indices, including the closing last-to-first
case.  Only the key order and the proved interval exclusion are used. -/
theorem circular_gap_implies_next {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ) (hk : StrictMono k)
    (i j : Fin n) (hij : i ≠ j)
    (hgap : ∀ r : Fin n, (if k i ≤ k j then k i ≤ k r ∧ k r ≤ k j
      else k i ≤ k r ∨ k r ≤ k j) → r = i ∨ r = j) : finRotate n i = j := by
  let : NeZero n := ⟨by omega⟩
  have hnone : 1 < n := by omega
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let r : Fin n := ⟨i.val + 1, by have := j.isLt; change i.val < j.val at hlt; omega⟩
    have hir : i < r := by change i.val < i.val + 1; omega
    have hrj : r ≤ j := by change i.val + 1 ≤ j.val; change i.val < j.val at hlt; omega
    have hrgap := hgap r (by
      rw [ite_eq_left (hk.monotone hlt.le)]
      exact ⟨(hk hir).le, hk.monotone hrj⟩)
    have hrjEq : r = j := hrgap.resolve_left hir.ne'
    have hrval := congrArg Fin.val hrjEq
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hnone,
      Nat.mod_eq_of_lt r.isLt]
    exact hrval
  · have hlast : i.val + 1 = n := by
      by_contra hnot
      have hirange : i.val + 1 < n := by have := i.isLt; omega
      let r : Fin n := ⟨i.val + 1, hirange⟩
      have hir : i < r := by change i.val < i.val + 1; omega
      have hrgap := hgap r (by rw [ite_eq_right (not_le.mpr (hk hgt))]; exact Or.inl (hk hir).le)
      rcases hrgap with heq | heq
      · exact hir.ne' heq
      · have := congrArg Fin.val heq
        change j.val < i.val at hgt
        dsimp only [r] at this
        omega
    have hjzero : j.val = 0 := by
      by_contra hnot
      let r : Fin n := ⟨0, by omega⟩
      have hrj : r < j := by change 0 < j.val; omega
      have hrgap := hgap r (by rw [ite_eq_right (not_le.mpr (hk hgt))]; exact Or.inr (hk hrj).le)
      rcases hrgap with heq | heq
      · have := congrArg Fin.val heq
        change j.val < i.val at hgt
        dsimp only [r] at this
        omega
      · exact hrj.ne heq
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hnone, hlast, Nat.mod_self]
    exact hjzero.symm

end WP.Geometry.CircularSectors

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Every actual nondegenerate supporting contact joins genuine cyclic neighbors of the
same complete actual vertex order; the orientation is constructed, not hypothesized. -/
theorem nondegenerate_contact_has_adjacent_order_indices (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (γ : F)
    (hγ : (kleinComparisonAffine o ((γ : Γ) • o)).contLinear ≠ 0) (a b : ℂ)
    (ha : a ∈ dirichletVertices Γ o F) (hb : b ∈ dirichletVertices Γ o F)
    (hfa : kleinDistanceForm o ((γ : Γ) • o) a = 0)
    (hfb : kleinDistanceForm o ((γ : Γ) • o) b = 0) (hab : a ≠ b) :
    ∃ i j : Fin (dirichletVertices Γ o F).card,
      ((a = orderedDirichletVertex Γ o F hD i ∧ b = orderedDirichletVertex Γ o F hD j) ∨
       (b = orderedDirichletVertex Γ o F hD i ∧ a = orderedDirichletVertex Γ o F hD j)) ∧
      finRotate (dirichletVertices Γ o F).card i = j := by
  let f : F → ℂ →ᴬ[ℝ] ℝ := fun r => kleinComparisonAffine o ((r : Γ) • o)
  have heq : affineRegion f = fullKleinPolyhedron Γ o F := affineRegion_comparisons Γ o F
  have hae : a ∈ (affineRegion f).extremePoints ℝ := by
    rw [heq]
    exact (mem_dirichletVertices_iff Γ o F a).mp ha
  have hbe : b ∈ (affineRegion f).extremePoints ℝ := by
    rw [heq]
    exact (mem_dirichletVertices_iff Γ o F b).mp hb
  obtain ⟨u, v, horient, hpos, hsector⟩ :=
    CircularSectors.supporting_circular_extremes_eq_pair f γ hγ
    (klein o) (by rw [heq]; exact klein_center_interior_full Γ o F hD)
    ⟨hae.1, hfa⟩ ⟨hbe.1, hfb⟩ hae hbe hab
  have huV : u ∈ dirichletVertices Γ o F := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [ha, hb]
  have hvV : v ∈ dirichletVertices Γ o F := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hb, ha]
  obtain ⟨i, j, hui, hvj⟩ := supporting_segment_endpoints_have_order_indices Γ o F hD u v huV hvV
  have huv : u ≠ v := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
  have hij : i ≠ j := by intro he; apply huv; rw [hui, hvj, he]
  have hnext : finRotate (dirichletVertices Γ o F).card i = j := by
    apply CircularSectors.circular_gap_implies_next
      (by have := three_le_dirichletVertices_card Γ hf o F hD; omega)
      (fun r => (orderedDirichletVertex Γ o F hD r - klein o).arg)
      (orderedDirichletVertex_arg_strictMono Γ o F hD) i j hij
    intro r hr
    have hp : orderedDirichletVertex Γ o F hD r ∈ (affineRegion f).extremePoints ℝ := by
      rw [heq]
      exact orderedDirichletVertex_mem_extremePoints Γ o F hD r
    have hs : orderedDirichletVertex Γ o F hD r - klein o ∈
        CircularSectors.principalCircularInterval (u - klein o) (v - klein o) := by
      change (if (u - klein o).arg ≤ (v - klein o).arg then _ else _)
      rw [hui, hvj]
      exact hr
    have hpv : orderedDirichletVertex Γ o F hD r ∈ ({u, v} : Set ℂ) := by
      rw [← hsector]
      exact ⟨hp, hs⟩
    rcases hpv with he | he
    · exact Or.inl (orderedDirichletVertex_injective Γ o F hD (he.trans hui))
    · exact Or.inr (orderedDirichletVertex_injective Γ o F hD (he.trans hvj))
  refine ⟨i, j, ?_, hnext⟩
  rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl ⟨hui, hvj⟩, Or.inr ⟨hui, hvj⟩]

/-- All actual frontier points occur on the cyclic neighbor chords.  The reverse inclusion,
which asserts every such chord is supporting, remains a separate obligation. -/
theorem frontier_subset_cyclic_neighbour_chords (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    frontier (fullKleinPolyhedron Γ o F) ⊆ ⋃ i : Fin (dirichletVertices Γ o F).card,
      segment ℝ (orderedDirichletVertex Γ o F hD i)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := by
  obtain ⟨J, a, b, hcover, hj⟩ := exists_dirichlet_supporting_segment_cover Γ hf o F hD
  intro x hx
  rw [hcover] at hx
  obtain ⟨r, hxr⟩ := mem_iUnion.mp hx
  obtain ⟨hnz, hcontact, ha, hb, _, _, _⟩ := hj r
  have hfa : kleinDistanceForm o (((r : F) : Γ) • o) (a r) = 0 := by
    have hh : a r ∈ {w ∈ fullKleinPolyhedron Γ o F |
        kleinDistanceForm o (((r : F) : Γ) • o) w = 0} := by
      rw [hcontact]
      exact left_mem_segment ℝ (a r) (b r)
    exact hh.2
  have hfb : kleinDistanceForm o (((r : F) : Γ) • o) (b r) = 0 := by
    have hh : b r ∈ {w ∈ fullKleinPolyhedron Γ o F |
        kleinDistanceForm o (((r : F) : Γ) • o) w = 0} := by
      rw [hcontact]
      exact right_mem_segment ℝ (a r) (b r)
    exact hh.2
  by_cases hab : a r = b r
  · have hxEq : x = a r := by simpa only [hab, segment_same, mem_singleton_iff] using hxr
    obtain ⟨i, _, hai, _⟩ :=
      supporting_segment_endpoints_have_order_indices Γ o F hD (a r) (a r) ha ha
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [hxEq, hai]
    exact left_mem_segment ℝ _ _
  · obtain ⟨i, j, hends, hnext⟩ := nondegenerate_contact_has_adjacent_order_indices Γ hf o F hD
      (r : F) hnz (a r) (b r) ha hb hfa hfb hab
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [hnext]
    rcases hends with ⟨hai, hbj⟩ | ⟨hbi, haj⟩
    · rwa [← hai, ← hbj]
    · rw [← hbi, ← haj, segment_symm]
      exact hxr

/-- Original actual eighth-core center and comparisons producing the cyclic-chord frontier
cover.  This asserts only the displayed inclusion, not the unproved reverse inclusion. -/
theorem exists_actual_frontier_cyclic_chord_cover (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        3 ≤ (dirichletVertices Γ o F).card ∧
        frontier (fullKleinPolyhedron Γ o F) ⊆
          ⋃ i : Fin (dirichletVertices Γ o F).card,
            segment ℝ (orderedDirichletVertex Γ o F hD i)
              (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, three_le_dirichletVertices_card Γ hf o F hD,
    frontier_subset_cyclic_neighbour_chords Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet
