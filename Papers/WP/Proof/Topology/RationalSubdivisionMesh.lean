import Papers.WP.Proof.Topology.RationalSingularSubdivisionHomotopy
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

abbrev weightVector {m : ℕ} (x : delta m) : Fin (m + 1) → ℝ := x.weights

@[instance_reducible] def simplexMetric (m : ℕ) : MetricSpace (delta m) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).comapMetricSpace _

def ratio (n : ℕ) : ℝ := (n : ℝ) / (n + 1)

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity
lemma ratio_lt_one (n : ℕ) : ratio n < 1 := by
  unfold ratio
  exact (div_lt_one (by positivity)).mpr (by linarith)
lemma ratio_mono (n : ℕ) : ratio n ≤ ratio (n + 1) := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

lemma weightVector_interpolate {m n : ℕ} (v : affineVertices m n) (t : delta n) :
    weightVector (interpolate v t) = ∑ i, t.weights i • weightVector (v i) := by
  ext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using interpolate_weights v t j

lemma weightVector_center {m n : ℕ} (v : affineVertices m n) :
    weightVector (center v) = ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i, weightVector (v i) := by
  rw [center, weightVector_interpolate]
  simp only [StdSimplex.weights_barycenter_apply, Fintype.card_fin, Finset.smul_sum]

lemma interpolate_mem_convexHull {m n : ℕ} (v : affineVertices m n) (t : delta n) :
    weightVector (interpolate v t) ∈ convexHull ℝ (Set.range (weightVector ∘ v)) := by
  rw [weightVector_interpolate]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _; exact t.weights_nonneg i
  · exact t.total_of_fintype
  · intro i _; exact subset_convexHull ℝ _ ⟨i, rfl⟩

def vertexBound {m n : ℕ} (v : affineVertices m n) (D : ℝ) : Prop :=
  ∀ i j, dist (weightVector (v i)) (weightVector (v j)) ≤ D

lemma vertexBound_nonneg {m n : ℕ} {v : affineVertices m n} {D : ℝ}
    (h : vertexBound v D) : 0 ≤ D := by simpa using h 0 0

lemma center_vertex_bound {m n : ℕ} (v : affineVertices m n) {D : ℝ}
    (h : vertexBound v D) (i : Fin (n + 1)) :
    dist (weightVector (center v)) (weightVector (v i)) ≤ ratio n * D := by
  classical
  have hv : weightVector (center v) - weightVector (v i) =
      ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ j, (weightVector (v j) - weightVector (v i)) := by
    rw [weightVector_center, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp only [Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hn, one_smul]
  have he : (∑ j, (weightVector (v j) - weightVector (v i))) =
      ∑ j ∈ Finset.univ.erase i, (weightVector (v j) - weightVector (v i)) := by
    simpa using (Finset.sum_erase_add (s := Finset.univ)
      (fun j => weightVector (v j) - weightVector (v i)) (Finset.mem_univ i)).symm
  have hs : ‖∑ j ∈ Finset.univ.erase i, (weightVector (v j) - weightVector (v i))‖ ≤
      (n : ℝ) * D := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖weightVector (v j) - weightVector (v i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, D := by
        apply Finset.sum_le_sum
        intro j _
        exact h j i
      _ = (n : ℝ) * D := by simp
  rw [dist_eq_norm, hv, he, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹)]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ratio n * D := by simp only [ratio, Nat.cast_add, Nat.cast_one]; ring

lemma center_hull_bound {m n : ℕ} (v : affineVertices m n) {D : ℝ}
    (h : vertexBound v D) {x : Fin (m + 1) → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range (weightVector ∘ v))) :
    dist (weightVector (center v)) x ≤ ratio n * D := by
  obtain ⟨y, ⟨i, rfl⟩, hy⟩ := convexHull_exists_dist_ge hx (weightVector (center v))
  have hy' : dist (weightVector (center v)) x ≤
      dist (weightVector (center v)) (weightVector (v i)) := by
    calc
      _ = dist x (weightVector (center v)) := dist_comm _ _
      _ ≤ dist ((weightVector ∘ v) i) (weightVector (center v)) := hy
      _ = _ := dist_comm _ _
  exact hy'.trans (center_vertex_bound v h i)

/-- Actual recursive barycentric flags; signs and possible cancellation are not erased. -/
def barycentricChild {m : ℕ} : (n : ℕ) → affineVertices m n → affineVertices m n → Prop :=
  Nat.rec (motive := fun n => affineVertices m n → affineVertices m n → Prop)
    (fun v w => w = v)
    (fun n previous v w => ∃ i : Fin (n + 2), ∃ u : affineVertices m n,
      previous (v ∘ i.succAbove) u ∧ w = Fin.cons (center v) u)

lemma barycentricChild_zero {m : ℕ} (v w : affineVertices m 0) :
    barycentricChild 0 v w ↔ w = v := Iff.rfl

lemma barycentricChild_succ {m n : ℕ} (v w : affineVertices m (n + 1)) :
    barycentricChild (n + 1) v w ↔ ∃ i : Fin (n + 2), ∃ u : affineVertices m n,
      barycentricChild n (v ∘ i.succAbove) u ∧ w = Fin.cons (center v) u := Iff.rfl


lemma barycentricChild_vertex_hull {m n : ℕ} {v w : affineVertices m n}
    (h : barycentricChild n v w) (j : Fin (n + 1)) :
    weightVector (w j) ∈ convexHull ℝ (Set.range (weightVector ∘ v)) := by
  induction n with
  | zero =>
    obtain rfl := h
    exact subset_convexHull ℝ _ ⟨j, rfl⟩
  | succ n ih =>
    obtain ⟨i, u, hu, rfl⟩ := h
    refine Fin.cases ?_ (fun j => ?_) j
    · exact interpolate_mem_convexHull v StdSimplex.barycenter
    · apply convexHull_mono _ (ih hu j)
      rintro _ ⟨k, rfl⟩
      exact ⟨i.succAbove k, rfl⟩

lemma barycentricChild_bound {m n : ℕ} {v w : affineVertices m n}
    (hc : barycentricChild n v w) {D : ℝ} (h : vertexBound v D) :
    vertexBound w (ratio n * D) := by
  induction n with
  | zero =>
    obtain rfl := hc
    intro i j
    have hij : i = j := Fin.ext (by omega)
    subst j
    simp only [dist_self, ratio, Nat.cast_zero, zero_div, zero_mul, le_refl]
  | succ n ih =>
    obtain ⟨i, u, hu, rfl⟩ := hc
    have hf : vertexBound (v ∘ i.succAbove) D := fun j k => h _ _
    have ht := ih hu hf
    have hD := vertexBound_nonneg h
    have hh (j : Fin (n + 1)) : weightVector (u j) ∈
        convexHull ℝ (Set.range (weightVector ∘ v)) := by
      apply convexHull_mono _ (barycentricChild_vertex_hull hu j)
      rintro _ ⟨k, rfl⟩
      exact ⟨i.succAbove k, rfl⟩
    intro j k
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact (dist_self _).le.trans (mul_nonneg (ratio_nonneg _) hD)
      · exact center_hull_bound v h (hh k)
    · refine Fin.cases ?_ (fun k => ?_) k
      · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using
          center_hull_bound v h (hh j)
      · exact (ht j k).trans (mul_le_mul_of_nonneg_right (ratio_mono n) hD)


lemma chain_eq_sum_generators (S : SSet.{0}) (n : ℕ) (c : (chains S).X n) :
    c = ∑ v ∈ ((coordinates S n).hom c).support,
      ((coordinates S n).hom c) v • generator S v := by
  classical
  apply (coordinates S n).toLinearEquiv.injective
  change (coordinates S n).hom c = (coordinates S n).hom _
  simp only [map_sum, map_smul]
  calc
    _ = ∑ v ∈ ((coordinates S n).hom c).support,
        ((coordinates S n).hom c) v • Finsupp.single v (1 : ℚ) := by
      simpa only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one] using
        ((coordinates S n).hom c).sum_single.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun a : simplex S n →₀ ℚ => ((coordinates S n).hom c) v • a)
        (coordinates_generator S v).symm


lemma coefficient_map_source {S T : SSet.{0}} {n q : ℕ}
    (f : (chains S).X n ⟶ (chains T).X q) (c : (chains S).X n)
    (w : simplex T q) (hw : (coordinates T q).hom (f c) w ≠ 0) :
    ∃ v, (coordinates S n).hom c v ≠ 0 ∧
      (coordinates T q).hom (f (generator S v)) w ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply hw
  conv_lhs => rw [chain_eq_sum_generators S n c]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v hv
  rw [hn v (Finsupp.mem_support_iff.mp hv), mul_zero]

lemma subdivision_generator_succ {m n : ℕ} (v : affineVertices m (n + 1)) :
    subdivision m (n + 1) (affineGenerator v) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        cone m (center v) n (subdivision m n
          (affineGenerator (v ∘ i.succAbove))) := by
  have hh := congrArg (fun f : coefficient ⟶ (affineChains m).X (n + 1) => f 1)
    (iota_subdivision_succ v)
  change subdivision m (n + 1) (affineGenerator v) =
    cone m (center v) n (subdivision m n
      ((affineChains m).d (n + 1) n (affineGenerator v))) at hh
  rw [hh, boundary_generator]
  simp only [map_sum, map_zsmul]
  rfl

lemma cone_coefficient_source {m n : ℕ} (b : delta m) (c : (affineChains m).X n)
    (w : affineVertices m (n + 1))
    (hw : (affineCoordinates m (n + 1)).hom (cone m b n c) w ≠ 0) :
    ∃ u : affineVertices m n, (affineCoordinates m n).hom c u ≠ 0 ∧
      w = Fin.cons b u := by
  obtain ⟨u, hu, hwu⟩ := coefficient_map_source (cone m b n) c w hw
  refine ⟨u, hu, ?_⟩
  classical
  rw [cone_generator, coordinates_generator] at hwu
  by_contra hn
  exact hwu (Finsupp.single_eq_of_ne hn)

lemma subdivision_support_child {m n : ℕ} (v w : affineVertices m n)
    (hw : (affineCoordinates m n).hom (subdivision m n (affineGenerator v)) w ≠ 0) :
    barycentricChild n v w := by
  induction n with
  | zero =>
    change w = v
    simp only [subdivision_zero, ModuleCat.id_apply] at hw
    change (coordinates (vertexSet (delta m)) 0).hom (generator _ v) w ≠ 0 at hw
    rw [coordinates_generator] at hw
    by_contra hn
    exact hw (Finsupp.single_eq_of_ne hn)
  | succ n ih =>
    rw [subdivision_generator_succ] at hw
    simp only [map_sum, map_zsmul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply] at hw
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hi' : (affineCoordinates m (n + 1)).hom
        (cone m (center v) n (subdivision m n (affineGenerator (v ∘ i.succAbove)))) w ≠ 0 := by
      intro hz
      exact hi (by rw [hz, smul_zero])
    obtain ⟨u, hu, hwu⟩ := cone_coefficient_source (center v) _ w hi'
    exact ⟨i, u, ih _ _ hu, hwu⟩


def affineSubdivisionPower (m : ℕ) : ℕ → (affineChains m ⟶ affineChains m) :=
  Nat.rec (𝟙 _) (fun _ previous => previous ≫ subdivisionChain m)

@[simp] lemma affineSubdivisionPower_zero (m : ℕ) : affineSubdivisionPower m 0 = 𝟙 _ := rfl

lemma affineSubdivisionPower_succ_apply (m n k : ℕ) (c : (affineChains m).X n) :
    (affineSubdivisionPower m (k + 1)).f n c =
      subdivision m n ((affineSubdivisionPower m k).f n c) := rfl

lemma affineSubdivisionPower_bound {m n : ℕ} (v : affineVertices m n) {D : ℝ}
    (h : vertexBound v D) (k : ℕ) (w : affineVertices m n)
    (hw : (affineCoordinates m n).hom
      ((affineSubdivisionPower m k).f n (affineGenerator v)) w ≠ 0) :
    vertexBound w ((ratio n) ^ k * D) := by
  induction k generalizing w with
  | zero =>
    change (coordinates (vertexSet (delta m)) n).hom (generator _ v) w ≠ 0 at hw
    rw [coordinates_generator] at hw
    have he : w = v := by
      by_contra hn
      exact hw (Finsupp.single_eq_of_ne hn)
    subst w
    simpa using h
  | succ k ih =>
    rw [affineSubdivisionPower_succ_apply] at hw
    obtain ⟨u, hu, hwu⟩ := coefficient_map_source (subdivision m n) _ w hw
    have hc := subdivision_support_child u w hwu
    have hb := barycentricChild_bound hc (ih u hu)
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hb

lemma standard_vertexBound (n : ℕ) : vertexBound (identityVertices n) 1 := by
  intro i j
  exact (Metric.dist_le_diam_of_mem
    (StdSimplex.isBounded_range_toFun_comp_weights (Fin (n + 1)))
    (Set.mem_range_self _) (Set.mem_range_self _)).trans
      (StdSimplex.diam_range_toFun_comp_weights_subset_closedBall (Fin (n + 1)))

lemma interpolate_distance_bound {m n : ℕ} {v : affineVertices m n} {D : ℝ}
    (h : vertexBound v D) (s t : delta n) :
    dist (weightVector (interpolate v s)) (weightVector (interpolate v t)) ≤ D := by
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ :=
    convexHull_exists_dist_ge2 (interpolate_mem_convexHull v s)
      (interpolate_mem_convexHull v t)
  exact hij.trans (h i j)

lemma interpolate_image_diam {m n : ℕ} {v : affineVertices m n} {D : ℝ}
    (h : vertexBound v D) :
    let := simplexMetric m
    Metric.diam (Set.range (interpolate v)) ≤ D := by
  let := simplexMetric m
  apply Metric.diam_le_of_forall_dist_le (vertexBound_nonneg h)
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  exact interpolate_distance_bound h s t

lemma standard_iterated_image_mesh (n k : ℕ) (w : affineVertices n n)
    (hw : (affineCoordinates n n).hom
      ((affineSubdivisionPower n k).f n (affineGenerator (identityVertices n))) w ≠ 0) :
    letI := simplexMetric n
    Metric.diam (Set.range (interpolate w)) ≤ (ratio n) ^ k := by
  simpa only [mul_one] using interpolate_image_diam
    (affineSubdivisionPower_bound (identityVertices n) (standard_vertexBound n) k w hw)

lemma standard_zero_image_mesh (w : affineVertices 0 0) :
    letI := simplexMetric 0
    Metric.diam (Set.range (interpolate w)) = 0 := by
  let := simplexMetric 0
  apply Metric.diam_subsingleton
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  congr 1
  change StdSimplex ℝ (Fin 1) at s t
  exact Subsingleton.elim s t

end WP.Topology.RationalSubdivision
