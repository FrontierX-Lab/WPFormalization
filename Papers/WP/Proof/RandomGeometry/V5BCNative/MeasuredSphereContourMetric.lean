import Mathlib.Topology.MetricSpace.Gluing
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! The common metric in (Y.13) obtained from the original contour-labelled
horocycles and exact distances on the two metric carriers. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian

open Set Metric

/-- The actual retained core and the entire untrimmed surface use the
same metric with the limiting surface. The original horocycle net and
contour distances control the compact Hausdorff error in that metric. -/
theorem finite_sphere_contour_full_common_metric
    {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty I]
    (z : I → X) (p : I → Y) (hp : Function.Surjective p)
    (trim : X → X) (hKeep : ∀ t, z t ∈ range trim)
    (η δ ε : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hNet : ∀ x ∈ range trim, ∃ i, dist x (z i) ≤ η)
    (hDist : ∀ i j, |dist (z i) (z j)-dist (p i) (p j)| ≤ δ) :
    ∃ m : MetricSpace (X ⊕ Y),
      let := m
      Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
      (∀ i, dist (Sum.inl (z i)) (Sum.inr (p i)) = δ/2+ε) ∧
      (∀ x y t, dist (Sum.inl x) (Sum.inr y) ≤ dist x (z t) + dist (p t) y + (δ/2+ε)) ∧
      hausdorffDist (Sum.inl '' range trim) (range (Sum.inr : Y → X ⊕ Y)) ≤ η+(δ/2+ε) ∧
      ∀ o, hausdorffDist (Sum.inl '' (range trim ∪ {o})) (range (Sum.inr : Y → X ⊕ Y)) ≤
        η+(δ/2+ε)+dist o (trim o) := by
  let κ := δ/2+ε
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hδκ (i j : I) : |dist (z i) (z j)-dist (p i) (p j)| ≤ 2*κ := by
    dsimp only [κ]
    linarith only [hDist i j,hε]
  let m := glueMetricApprox z p κ hκ hδκ
  refine ⟨m,?_⟩
  let := m
  have hL : Isometry (Sum.inl : X → X ⊕ Y) :=
    Isometry.of_dist_eq (fun x y => glueDist.eq_1 z p κ x y)
  have hR : Isometry (Sum.inr : Y → X ⊕ Y) :=
    Isometry.of_dist_eq (fun x y => glueDist.eq_2 z p κ x y)
  have hCross (i : I) : dist (Sum.inl (z i)) (Sum.inr (p i)) = κ :=
    glueDist_glued_points z p κ i
  have hBound (x : X) (y : Y) (t : I) :
      dist (Sum.inl x) (Sum.inr y) ≤ dist x (z t) + dist (p t) y + κ := by
    calc
      _ ≤ dist (Sum.inl x) (Sum.inl (z t)) + dist (Sum.inl (z t)) (Sum.inr y) := dist_triangle _ _ _
      _ ≤ dist (Sum.inl x) (Sum.inl (z t)) +
          (dist (Sum.inl (z t)) (Sum.inr (p t)) + dist (Sum.inr (p t)) (Sum.inr y)) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
      _ = _ := by rw [hL.dist_eq,hCross,hR.dist_eq]; ring
  have hClose (x : X) (hx : x ∈ range trim) :
      ∃ y : Y, dist (Sum.inl x) (Sum.inr y) ≤ η+κ := by
    obtain ⟨i,hi⟩ := hNet x hx
    exact ⟨p i, (hBound x (p i) i).trans (by rw [dist_self,add_zero]; exact add_le_add hi (le_refl κ))⟩
  refine ⟨hL,hR,hCross,hBound,?_,?_⟩
  · apply hausdorffDist_le_of_mem_dist (add_nonneg hη hκ.le)
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := hClose x hx
      exact ⟨Sum.inr y, mem_range_self _, hy⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨i,rfl⟩ := hp y
      refine ⟨Sum.inl (z i),mem_image_of_mem _ (hKeep i),?_⟩
      rw [dist_comm,hCross]
      linarith only [hη]
  · intro o
    apply hausdorffDist_le_of_mem_dist (add_nonneg (add_nonneg hη hκ.le) dist_nonneg)
    · rintro _ ⟨x,hx,rfl⟩
      rcases hx with hx | hx
      · obtain ⟨y,hy⟩ := hClose x hx
        exact ⟨Sum.inr y,mem_range_self _,hy.trans (le_add_of_nonneg_right dist_nonneg)⟩
      · have he : x = o := mem_singleton_iff.mp hx
        subst x
        obtain ⟨y,hy⟩ := hClose (trim o) (mem_range_self o)
        refine ⟨Sum.inr y,mem_range_self _,?_⟩
        have h := dist_triangle (Sum.inl o) (Sum.inl (trim o)) (Sum.inr y)
        rw [hL.dist_eq] at h
        linarith only [h,hy]
    · rintro _ ⟨y,rfl⟩
      obtain ⟨i,rfl⟩ := hp y
      refine ⟨Sum.inl (z i),mem_image_of_mem _ (Or.inl (hKeep i)),?_⟩
      rw [dist_comm,hCross]
      linarith only [hη,dist_nonneg (x:=o) (y:=trim o)]

/-- Uniform contour distance error and the actual horocycle net give a
single metric on the disjoint union. Both embeddings preserve the original
metrics, and every matched contour point and net point has the required
cross-distance bound in this same space. -/
theorem finite_sphere_contour_common_metric
    {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty I]
    (z : I → X) (p : I → Y) (hp : Function.Surjective p)
    (η δ ε : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hNet : ∀ x, ∃ i, dist x (z i) ≤ η)
    (hDist : ∀ i j, |dist (z i) (z j)-dist (p i) (p j)| ≤ δ) :
    ∃ m : MetricSpace (X ⊕ Y),
      let := m
      Isometry (Sum.inl : X → X ⊕ Y) ∧ Isometry (Sum.inr : Y → X ⊕ Y) ∧
      (∀ i, dist (Sum.inl (z i)) (Sum.inr (p i)) = δ/2+ε) ∧
      (∀ x i, dist x (z i) ≤ η → dist (Sum.inl x) (Sum.inr (p i)) ≤ η+δ/2+ε) ∧
      hausdorffDist (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y)) ≤ η+δ/2+ε := by
  obtain ⟨m,hL,hR,hCross,hPair,hHaus,_⟩ :=
    finite_sphere_contour_full_common_metric z p hp id (fun i => ⟨z i,rfl⟩) η δ ε hη hδ hε
      (fun x _ => hNet x) hDist
  refine ⟨m,hL,hR,hCross,?_,?_⟩
  · intro x i hi
    have h := hPair x (p i) i
    rw [dist_self,add_zero] at h
    linarith only [h,hi]
  · simpa only [range_id,image_univ,add_assoc] using hHaus

/-- The original relation pairs a retained point with the Brownian
projection of any contour time whose actual leaf is within η. -/
def finiteSphereCoreRelation
    {X Y I : Type*} [MetricSpace X] (K : Set X) (z : I → X) (p : I → Y) (η : ℝ) :
    Set (X × Y) :=
  {a | a.1 ∈ K ∧ ∃ t, a.2 = p t ∧ dist a.1 (z t) ≤ η}

/-- The two projections of the original finite relation are onto the
retained core and the limiting quotient. Its distortion is bounded by
the two net errors and the uniform original proxy error. -/
theorem finite_sphere_core_correspondence_distortion
    {X Y I : Type*} [MetricSpace X] [MetricSpace Y]
    (K : Set X) (z : I → X) (p : I → Y) (hp : Function.Surjective p)
    (η δ : ℝ) (hη : 0 ≤ η) (hKeep : ∀ t, z t ∈ K)
    (hNet : ∀ x ∈ K, ∃ t, dist x (z t) ≤ η)
    (hDist : ∀ t u, |dist (z t) (z u) - dist (p t) (p u)| ≤ δ) :
    let R := finiteSphereCoreRelation K z p η
    Prod.fst '' R = K ∧ Prod.snd '' R = univ ∧
      ∀ a ∈ R, ∀ b ∈ R, |dist a.1 b.1 - dist a.2 b.2| ≤ 2*η+δ := by
  intro R
  refine ⟨?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      exact hu.1
    · intro hx
      obtain ⟨t,ht⟩ := hNet x hx
      exact ⟨(x,p t),⟨hx,t,rfl,ht⟩,rfl⟩
  · ext y
    constructor
    · intro _
      exact mem_univ _
    · intro _
      obtain ⟨t,rfl⟩ := hp y
      exact ⟨(z t,p t),⟨hKeep t,t,rfl,by simpa only [dist_self] using hη⟩,rfl⟩
  · rintro ⟨x,y⟩ ⟨_,t,rfl,ht⟩ ⟨x',y'⟩ ⟨_,u,rfl,hu⟩
    obtain ⟨hLower,hUpper⟩ := abs_le.mp (hDist t u)
    have h₁ := dist_triangle x (z t) x'
    have h₂ := dist_triangle (z t) (z u) x'
    have h₃ := dist_triangle (z t) x (z u)
    have h₄ := dist_triangle x x' (z u)
    rw [dist_comm (z u) x'] at h₂
    rw [dist_comm (z t) x] at h₃
    apply abs_le.mpr
    change -(2*η+δ) ≤ dist x x' - dist (p t) (p u) ∧
      dist x x' - dist (p t) (p u) ≤ 2*η+δ
    constructor
    · linarith only [h₃,h₄,ht,hu,hLower]
    · linarith only [h₁,h₂,ht,hu,hUpper]

end WP.V5.Brownian
