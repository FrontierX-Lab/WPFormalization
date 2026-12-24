import Papers.WP.Proof.Topology.RationalFiniteNativeGraphHomology
import Mathlib.Topology.CWComplex.Classical.Finite

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric unitInterval _root_.Topology
open Topology CWComplex

namespace WP.Topology.RationalClassicalCW

variable {X : Type} [TopologicalSpace X] (C : Set X) [CWComplex C] [T2Space X]

/-- A closed parameter mapping to an open cell is necessarily its unique interior parameter. -/
lemma closed_open_fiber {n : ℕ} (i j : cell C n) {u v : Fin n → ℝ}
    (hu : u ∈ closedBall 0 1) (hv : v ∈ ball 0 1)
    (he : map n i u = map n j v) : i = j ∧ u = v := by
  have hy : map n i u ∈ openCell n j := ⟨v, hv, he.symm⟩
  have hu' : u ∈ ball 0 1 := by
    by_contra hn
    have hnorm : ‖u‖ = 1 := le_antisymm
      (by simpa only [mem_closedBall, dist_zero_right] using hu)
      (by simpa only [mem_ball, dist_zero_right, not_lt] using hn)
    have hb : map n i u ∈ cellFrontier n i :=
      ⟨u, by simpa only [mem_sphere, dist_zero_right] using hnorm, rfl⟩
    exact (disjoint_skeletonLT_openCell (C := C) (j := j) (le_refl (n : ℕ∞))).notMem_of_mem_left
      (cellFrontier_subset_skeletonLT n i hb) hy
  have hi : i = j := by
    by_contra hn
    exact (disjoint_openCell_of_ne (C := C) (i := i) (j := j)
      (by simpa using hn)).notMem_of_mem_left ⟨u, hu', rfl⟩ hy
  subst j
  exact ⟨rfl, (map n i).injOn (by rwa [source_eq]) (by rwa [source_eq]) he⟩

def nativeVertex (v : cell C 0) : X := map 0 v ![]
def nativeArc (e : cell C 1) (t : I) : X := map 1 e ![2 * (t : ℝ) - 1]

lemma affine_open (t : I) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    ![2 * (t : ℝ) - 1] ∈ ball (0 : Fin 1 → ℝ) 1 := by
  rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num)]
  intro i
  fin_cases i
  change |2 * (t : ℝ) - 1| < 1
  rw [abs_lt]
  constructor <;> linarith

lemma affine_arcParameter (u : Fin 1 → ℝ) (hu : u ∈ closedBall 0 1) :
    ![2 * (FiniteCycleArcs.arcParameter u : ℝ) - 1] = u := by
  funext i
  fin_cases i
  change 2 * (FiniteCycleArcs.arcParameter u : ℝ) - 1 = u 0
  rw [FiniteCycleArcs.arcParameter_closed u hu]
  ring

omit [T2Space X] in
lemma range_nativeArc (e : cell C 1) : range (nativeArc C e) = closedCell 1 e := by
  apply subset_antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, FiniteCycleArcs.affineParameter_closed t, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨FiniteCycleArcs.arcParameter u, congrArg (map 1 e) (affine_arcParameter u hu)⟩

omit [T2Space X] in
lemma nativeArc_continuous (e : cell C 1) : Continuous (nativeArc C e) := by
  exact (continuousOn 1 e).comp_continuous (by fun_prop)
    FiniteCycleArcs.affineParameter_closed

omit [T2Space X] in
lemma nativeArc_endpoints (e : cell C 1) :
    nativeArc C e 0 ∈ range (nativeVertex C) ∧
      nativeArc C e 1 ∈ range (nativeVertex C) := by
  have hb : cellFrontier 1 e ⊆ range (nativeVertex C) := by
    obtain ⟨v, w, h⟩ := exists_cellFrontier_one_eq e
    rw [h, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton]
    rintro x (rfl | rfl)
    · exact mem_range_self v
    · exact mem_range_self w
  constructor
  · apply hb
    rw [cellFrontier_one_eq]
    refine ⟨-1, by simp, ?_⟩
    congr 1
    ext i
    fin_cases i
    norm_num [nativeArc]
  · apply hb
    rw [cellFrontier_one_eq]
    refine ⟨1, by simp, ?_⟩
    congr 1
    ext i
    fin_cases i
    norm_num [nativeArc]

lemma nativeArc_fibers (i j : cell C 1) (s t : I)
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    (he : nativeArc C i s = nativeArc C j t) : i = j ∧ s = t := by
  obtain ⟨hij, hp⟩ := closed_open_fiber C i j
    (FiniteCycleArcs.affineParameter_closed s) (affine_open t h0 h1) he
  refine ⟨hij, Subtype.ext ?_⟩
  have hh := congrArg (fun u : Fin 1 → ℝ => u 0) hp
  simp only [Matrix.cons_val_zero] at hh
  linarith

omit [T2Space X] in
lemma nativeArc_avoids (j : cell C 1) (t : I)
    (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    nativeArc C j t ∉ range (nativeVertex C) := by
  rintro ⟨v, hv⟩
  have ht : nativeArc C j t ∈ openCell 1 j := ⟨_, affine_open t h0 h1, rfl⟩
  have hv' : nativeArc C j t ∈ openCell 0 v := by
    rw [openCell_zero_eq_singleton]
    exact hv.symm
  exact (disjoint_openCell_of_ne (C := C) (i := v) (j := j)
    (by intro h; have := congrArg Sigma.fst h; simp at this)).notMem_of_mem_left hv' ht

lemma native_graph_carrier :
    range (nativeVertex C) ∪ ⋃ e, range (nativeArc C e) = (skeleton C 1 : Set X) := by
  have hv : range (nativeVertex C) = (skeleton C 0 : Set X) := by
    ext x
    change (∃ v, nativeVertex C v = x) ↔ x ∈ skeleton C 0
    rw [mem_skeleton_iff]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨0, le_refl _, v, by simp [openCell_zero_eq_singleton, nativeVertex]⟩
    · rintro ⟨m, hm, v, hv⟩
      have hm' : m = 0 := by simpa using hm
      subst m
      rw [openCell_zero_eq_singleton] at hv
      exact ⟨v, hv.symm⟩
  simp_rw [range_nativeArc]
  rw [hv]
  exact skeleton_union_iUnion_closedCell_eq_skeleton_succ 0

/-- Uses precisely the original characteristic maps, including loop endpoints. -/
def nativeOneSkeleton : RationalNativeGraph.Data X (cell C 0) (cell C 1) where
  carrier := skeleton C 1
  vertex := nativeVertex C
  arc := nativeArc C
  vertex_injective := injective_map_zero C
  arc_continuous := nativeArc_continuous C
  endpoints := nativeArc_endpoints C
  fibers := nativeArc_fibers C
  avoids := nativeArc_avoids C
  cover := native_graph_carrier C

variable [CWComplex.FiniteType C]

local instance instFiniteCellEmptyCollectionSet_wPFormalization (n : ℕ) : _root_.Finite (cell C n) := CWComplex.FiniteType.finite_cell n

local instance instTopologicalSpaceCellEmptyCollectionSet_wPFormalization (n : ℕ) : TopologicalSpace (cell C n) := ⊥
local instance instDiscreteTopologyCellEmptyCollectionSet_wPFormalization (n : ℕ) : DiscreteTopology (cell C n) := ⟨rfl⟩

lemma oneSkeleton_finite (n : ℕ) :
    Module.Finite ℚ (RationalHomology.group ↥(skeleton C 1) n) :=
  RationalNativeGraph.finite (nativeOneSkeleton C) n

lemma oneSkeleton_higher_isZero (n : ℕ) :
    CategoryTheory.Limits.IsZero (RationalHomology.group ↥(skeleton C 1) (n + 2)) :=
  RationalNativeGraph.higher_isZero (nativeOneSkeleton C) n

lemma oneSkeleton_euler :
    (Module.finrank ℚ (RationalHomology.group ↥(skeleton C 1) 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group ↥(skeleton C 1) 1) =
        (Nat.card (cell C 0) : ℤ) - Nat.card (cell C 1) :=
  RationalNativeGraph.euler_identity (nativeOneSkeleton C)

lemma oneSkeleton_compact : IsCompact (skeleton C 1 : Set X) := by
  rw [← native_graph_carrier C]
  apply IsCompact.union (Set.finite_range _).isCompact
  apply isCompact_iUnion
  intro e
  rw [range_nativeArc]
  exact isCompact_closedCell

end WP.Topology.RationalClassicalCW
