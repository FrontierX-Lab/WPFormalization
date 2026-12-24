import Papers.WP.Proof.Geometry.CompactConvexOrderedPolygon
import Papers.WP.Proof.Geometry.KleinRadialNull
import Papers.WP.Proof.Geometry.CanonicalTriangleDefectNonnegative

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.CenterFans

/-- Closed fan intersections lie on one actual separating radial line. -/
lemma closedFan_inter_subset_radial_of_lt {m : ℕ} {p : Fin (m + 3) → ℂ}
    (hp : StrictConvexCycle p) (i j : Fin (m + 1)) (hij : i < j) :
    fanTriangle p i ∩ fanTriangle p j ⊆ radialLine (p 0) (p j.castSucc.succ) := by
  let a := p 0
  let b := p j.castSucc.succ
  have hleft : fanTriangle p i ⊆ {z | 0 ≤ orient b a z} := by
    apply convexHull_orient_nonneg
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simp [a]
    · rw [orient_cyclic]
      exact rays_orientation_nonneg hp i.castSucc j.castSucc (by exact hij.le)
    · rw [orient_cyclic]
      exact rays_orientation_nonneg hp i.succ j.castSucc (by
        change i.val + 1 ≤ j.val
        exact hij)
  have hright : fanTriangle p j ⊆ {z | 0 ≤ orient a b z} := by
    apply convexHull_orient_nonneg
    intro z hz
    rcases hz with rfl | rfl | rfl
    · simp [a]
    · simp [b]
    · exact (fan_orientation_pos hp j).le
  intro z hz
  have hl := hleft hz.1
  have hr := hright hz.2
  change 0 ≤ orient b a z at hl
  change 0 ≤ orient a b z at hr
  change orient a b z = 0
  rw [orient_reverse] at hl
  linarith

variable {m : ℕ} (p : Fin (m + 3) → ℍ)

/-- The actual closed geodesic triangle with the original first vertex as root. -/
def vertexRootFanTriangle (i : Fin (m + 1)) : Set ℍ :=
  canonicalClosedDiskTriangle (p 0) (klein (p i.castSucc.succ)) (klein (p i.succ.succ))

lemma isClosed_vertexRootFanTriangle (i : Fin (m + 1)) :
    IsClosed (vertexRootFanTriangle p i) :=
  (Set.Finite.isClosed_convexHull ℝ (by simp)).preimage continuous_klein

/-- Nullity is in the original Poincare measure, not Euclidean nullity transported by a homeo. -/
theorem vertexRootFan_pairwise_aedisjoint (hp : StrictConvexCycle (fun k => klein (p k))) :
    Pairwise (fun i j : Fin (m + 1) => AEDisjoint volume
      (vertexRootFanTriangle p i) (vertexRootFanTriangle p j)) := by
  have step (i j : Fin (m + 1)) (hij : i < j) : AEDisjoint volume
      (vertexRootFanTriangle p i) (vertexRootFanTriangle p j) := by
    have hne : klein (p j.castSucc.succ) - klein (p 0) ≠ 0 := by
      intro he
      have hh := fan_orientation_pos hp j
      rw [sub_eq_zero.mp he] at hh
      simp [orient, cross] at hh
    change volume (_ ∩ _) = 0
    apply measure_mono_null _ (volume_klein_radialLine (p 0) _ hne)
    intro z hz
    exact closedFan_inter_subset_radial_of_lt hp i j hij ⟨hz.1, hz.2⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact step i j hlt
  · exact (step j i hgt).symm

/-- The entire original closed Klein hull has this genuine closed vertex-rooted fan. -/
theorem preimage_convexHull_eq_vertexRootFan (hp : StrictConvexCycle (fun k => klein (p k))) :
    klein ⁻¹' convexHull ℝ (range (fun k => klein (p k))) =
      ⋃ i, vertexRootFanTriangle p i := by
  rw [convexHull_eq_fan hp, preimage_iUnion]
  rfl

/-- Actual finite additivity for the original Poincare volumes of the closed fan. -/
theorem volume_preimage_convexHull_eq_sum_vertexRootFan
    (hp : StrictConvexCycle (fun k => klein (p k))) :
    volume (klein ⁻¹' convexHull ℝ (range (fun k => klein (p k)))) =
      ∑ i, volume (vertexRootFanTriangle p i) := by
  rw [preimage_convexHull_eq_vertexRootFan p hp,
    measure_iUnion₀ (vertexRootFan_pairwise_aedisjoint p hp)
      (fun i => (isClosed_vertexRootFanTriangle p i).measurableSet.nullMeasurableSet), tsum_fintype]

/-- Every actual fan triangle has its genuine finite canonical triangle formula. -/
theorem volume_vertexRootFanTriangle (hp : StrictConvexCycle (fun k => klein (p k)))
    (i : Fin (m + 1)) :
    volume (vertexRootFanTriangle p i) = ENNReal.ofReal
      (closedDiskTriangleDefect (p 0) (klein (p i.castSucc.succ)) (klein (p i.succ.succ))) := by
  rw [vertexRootFanTriangle, volume_canonical_finiteTriangle _ _ _ (fan_orientation_pos hp i).ne']
  simp only [closedDiskTriangleDefect, closedDiskVertexAngle_klein]

theorem vertexRootFanTriangle_defect_nonneg (hp : StrictConvexCycle (fun k => klein (p k)))
    (i : Fin (m + 1)) :
    0 ≤ closedDiskTriangleDefect (p 0) (klein (p i.castSucc.succ)) (klein (p i.succ.succ)) :=
  closedDiskTriangleDefect_nonneg _ _ _ (klein_norm_lt_one _).le (klein_norm_lt_one _).le
    (fan_orientation_pos hp i).ne'



/-- The same original vertex-rooted closed triangles with arbitrary original n. -/
def closedPolygonFanTriangle {n : ℕ} (q : Fin n → ℍ) (hn : 3 ≤ n) (i : Fin (n - 2)) : Set ℍ :=
  klein ⁻¹' polygonFanTriangle (fun k => klein (q k)) hn i

theorem preimage_convexHull_eq_closedPolygonFan {n : ℕ} (q : Fin n → ℍ) (hn : 3 ≤ n)
    (hq : StrictConvexCycle (fun k => klein (q k))) :
    klein ⁻¹' convexHull ℝ (range (fun k => klein (q k))) =
      ⋃ i, closedPolygonFanTriangle q hn i := by
  rw [polygon_convexHull_eq_fan _ hn hq, preimage_iUnion]
  rfl

theorem closedPolygonFan_pairwise_aedisjoint {n : ℕ} (q : Fin n → ℍ) (hn : 3 ≤ n)
    (hq : StrictConvexCycle (fun k => klein (q k))) :
    Pairwise (fun i j => AEDisjoint volume
      (closedPolygonFanTriangle q hn i) (closedPolygonFanTriangle q hn j)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  intro i j hij
  let i' : Fin (m + 1) := ⟨i.val, by have := i.isLt; omega⟩
  let j' : Fin (m + 1) := ⟨j.val, by have := j.isLt; omega⟩
  have hne : i' ≠ j' := by
    intro heq
    apply hij
    exact Fin.ext (congrArg Fin.val heq)
  have h := vertexRootFan_pairwise_aedisjoint q hq hne
  simpa [closedPolygonFanTriangle, polygonFanTriangle, vertexRootFanTriangle,
    canonicalClosedDiskTriangle, fanTriangle, i', j', Fin.succ, Fin.castSucc, Nat.add_assoc] using h


theorem volume_preimage_convexHull_eq_sum_closedPolygonFan {n : ℕ} (q : Fin n → ℍ)
    (hn : 3 ≤ n) (hq : StrictConvexCycle (fun k => klein (q k))) :
    volume (klein ⁻¹' convexHull ℝ (range (fun k => klein (q k)))) =
      ∑ i, volume (closedPolygonFanTriangle q hn i) := by
  have hclosed (i) : IsClosed (closedPolygonFanTriangle q hn i) :=
    (Set.Finite.isClosed_convexHull ℝ (by simp)).preimage continuous_klein
  rw [preimage_convexHull_eq_closedPolygonFan q hn hq,
    measure_iUnion₀ (closedPolygonFan_pairwise_aedisjoint q hn hq)
      (fun i => (hclosed i).measurableSet.nullMeasurableSet), tsum_fintype]

end WP.Geometry.HyperbolicModel.ConvexDomain
