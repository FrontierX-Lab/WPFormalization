import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open FiniteCut

/-- All complete geodesics in the actual frontier, deduplicated as whole point sets. -/
def BoundaryWall (C : Set ℍ) : Type :=
  {L : Set ℍ // ∃ P : SL(2, ℝ), range (conjugateAxis P) = L ∧ L ⊆ frontier C}

lemma exists_positive_wall_frame (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) :
    ∃ P : SL(2, ℝ), range (conjugateAxis P) = i.val ∧ 0 < (P⁻¹ • o).re := by
  obtain ⟨P, he, hP⟩ := i.property
  have hn : (P⁻¹ • o).re ≠ 0 := by
    intro hz
    exact disjoint_interior_frontier.le_bot
      ⟨ho, hP (he ▸ (frame_axis_iff P o).mpr hz)⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨P * Classification.quarterTurn, ?_, ?_⟩
    · exact (WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn P).trans he
    · simp only [mul_inv_rev, mul_smul]
      exact quarterTurn_inv_positive (P⁻¹ • o) hneg
  · exact ⟨P, he, hpos⟩

/-- The chosen frame uses the original C side; its lift will be choice independent. -/
def wallFrame (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) : SL(2, ℝ) :=
  (exists_positive_wall_frame C o ho i).choose

lemma wallFrame_spec (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) :
    range (conjugateAxis (wallFrame C o ho i)) = i.val ∧
      0 < ((wallFrame C o ho i)⁻¹ • o).re :=
  (exists_positive_wall_frame C o ho i).choose_spec

/-- The negative strict halfplane of this genuine positively oriented boundary frame. -/
def wallOutside (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) : Set ℍ :=
  {x | ((wallFrame C o ho i)⁻¹ • x).re < 0}

/-- The oriented matrix belongs to GL, with its determinant minus one sign retained. -/
def wallReflection (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) : GL (Fin 2) ℝ := reflectionLift (wallFrame C o ho i)

lemma wall_inside_nonneg (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (x : ℍ) (hx : x ∈ C) :
    0 ≤ ((wallFrame C o ho i)⁻¹ • x).re := by
  let P := wallFrame C o ho i
  have hP : range (conjugateAxis P) ⊆ frontier C := (wallFrame_spec C o ho i).1 ▸
    i.property.choose_spec.2
  have hoP : 0 < boundaryAxisAffine P (klein o) :=
    (boundaryAffine_pos_iff P o).mpr (wallFrame_spec C o ho i).2
  have hh := (boundaryAffine_domain_support C o hconv ho P hP).2 _ ⟨x, hx, rfl⟩
  have hn : ¬ boundaryAxisAffine P (klein o) < 0 := hoP.le.not_gt
  simp only [centerOrientedAffine, hn, ↓reduceIte, ContinuousAffineMap.neg_apply,
    neg_nonpos] at hh
  obtain ⟨k, hk, he⟩ := boundaryAffine_positive_factor P x
  rw [he] at hh
  exact (nonneg_of_mul_nonneg_right hh hk)

lemma wall_interior_positive (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (x : ℍ) (hx : x ∈ interior C) :
    0 < ((wallFrame C o ho i)⁻¹ • x).re := by
  have hle := wall_inside_nonneg C hconv o ho i x (interior_subset hx)
  apply lt_of_le_of_ne hle
  intro hz
  have haxis := (frame_axis_iff (wallFrame C o ho i) x).mpr hz.symm
  have hf : x ∈ frontier C := i.property.choose_spec.2 ((wallFrame_spec C o ho i).1 ▸ haxis)
  exact disjoint_interior_frontier.le_bot ⟨hx, hf⟩

/-- The chosen interior point changes neither the oriented matrix nor the entire exterior. -/
theorem wallReflection_center_independent (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o p : ℍ) (ho : o ∈ interior C) (hp : p ∈ interior C) (i : BoundaryWall C) :
    wallReflection C o ho i = wallReflection C p hp i ∧
      wallOutside C o ho i = wallOutside C p hp i := by
  have he := (wallFrame_spec C o ho i).1.trans (wallFrame_spec C p hp i).1.symm
  have hpos := wall_interior_positive C hconv o ho i p hp
  refine ⟨reflectionLift_frame_independent _ _ he p hpos (wallFrame_spec C p hp i).2, ?_⟩
  ext x
  exact same_axis_positive_negative_iff _ _ he p hpos (wallFrame_spec C p hp i).2 x

lemma wallOutside_disjoint_domain (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) :
    Disjoint (wallOutside C o ho i) C := by
  rw [Set.disjoint_left]
  exact fun x hx hy => (wall_inside_nonneg C hconv o ho i x hy).not_gt hx

lemma wallOutside_preconnected (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) : IsPreconnected (wallOutside C o ho i) := by
  have he : wallOutside C o ho i =
      {y : ℍ | boundaryAxisAffine (wallFrame C o ho i) (klein y) < 0} := by
    ext y
    exact (boundaryAffine_neg_iff _ y).symm
  rw [he]
  exact affine_open_side_preconnected _

/-- Every original complete axis point is approached from its actual negative halfplane. -/
lemma axis_subset_closure_negative (P : SL(2, ℝ)) :
    range (conjugateAxis P) ⊆ closure {y : ℍ | (P⁻¹ • y).re < 0} := by
  intro x hx
  let q := P⁻¹ • x
  have hq : q.re = 0 := (frame_axis_iff P x).mp hx
  let v : ℝ → ℍ := fun t => ⟨⟨t, q.im⟩, q.im_pos⟩
  have hv : Continuous v := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have he : UpperHalfPlane.coe ∘ v = (fun t : ℝ => (t : ℂ) + q.im * Complex.I) := by
      funext t
      apply Complex.ext <;> simp [v]
    rw [he]
    fun_prop
  have hv0 : P • v 0 = x := by
    have hve : v 0 = q := by apply UpperHalfPlane.ext; apply Complex.ext <;> simp [v, hq]
    rw [hve]
    exact smul_inv_smul P x
  have h0 : (0 : ℝ) ∈ closure (Iio 0) := by rw [closure_Iio]; exact show (0 : ℝ) ≤ 0 from le_rfl
  have hh := mem_closure_image ((continuous_const_smul P).comp hv).continuousAt h0
  change P • v 0 ∈ closure ((fun t => P • v t) '' Iio 0) at hh
  rw [hv0] at hh
  apply closure_mono (s := (fun t => P • v t) '' Iio 0) _ hh
  rintro y ⟨t, ht, rfl⟩
  change (P⁻¹ • (P • v t)).re < 0
  rw [inv_smul_smul]
  exact ht

/-- Distinct real C-frontier walls have disjoint complete axes. -/
lemma boundaryWall_disjoint (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C)
    (i j : BoundaryWall C) (hij : i ≠ j) : Disjoint i.val j.val := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨P, hP, hp⟩ := i.property
  obtain ⟨Q, hQ, hq⟩ := j.property
  have he := boundaryLine_eq_of_meet C hgeo P Q (hP ▸ hp) (hQ ▸ hq)
    ⟨x, hP ▸ hxi, hQ ▸ hxj⟩
  exact hij (Subtype.ext (hP.symm.trans (he.trans hQ)))

/-- These are all frontier walls: their entire point sets cover the original frontier. -/
theorem boundaryWall_union (C : Set ℍ) (hgeo : LocallyGeodesicBoundary C) :
    (⋃ i : BoundaryWall C, i.val) = frontier C := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact i.property.choose_spec.2 hxi
  · intro hx
    obtain ⟨P, hxP, hP⟩ := normalized_complete_boundary C hgeo x hx
    exact mem_iUnion.mpr ⟨⟨range (conjugateAxis P), P, rfl, hP⟩, hxP⟩

/-- The entire other exterior is strictly on the original C side of this wall. -/
theorem wallOutside_other_positive_of_disjoint (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C) (hij : Disjoint i.val j.val)
    (y : ℍ) (hy : y ∈ wallOutside C o ho j) :
    0 < ((wallFrame C o ho i)⁻¹ • y).re := by
  let P := wallFrame C o ho i
  let Q := wallFrame C o ho j
  let f : ℍ → ℝ := fun x => (P⁻¹ • x).re
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hn : ∀ x ∈ wallOutside C o ho j, f x ≠ 0 := by
    intro x hx hz
    have hxi : x ∈ i.val := (wallFrame_spec C o ho i).1 ▸ (frame_axis_iff P x).mpr hz
    have hxC := hc.frontier_subset (i.property.choose_spec.2 hxi)
    exact Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho j) hx hxC
  have hnonpos : ¬ f y < 0 := by
    intro hneg
    have hall : ∀ x ∈ wallOutside C o ho j, f x ≤ 0 := by
      intro x hx
      rcases same_strict_sign (wallOutside_preconnected C o ho j) f hf.continuousOn hn
        y x hy hx with hpos | hneg'
      · exact (hneg.not_gt hpos.1).elim
      · exact hneg'.2.le
    have hcl : closure (wallOutside C o ho j) ⊆ {x | f x ≤ 0} :=
      closure_minimal hall (isClosed_le hf continuous_const)
    let x := conjugateAxis Q 0
    have hxj : x ∈ j.val := (wallFrame_spec C o ho j).1 ▸ mem_range_self 0
    have hxC := hc.frontier_subset (j.property.choose_spec.2 hxj)
    have hxle := hcl (axis_subset_closure_negative Q (mem_range_self 0))
    have hxge := wall_inside_nonneg C hconv o ho i x hxC
    have hxzero : f x = 0 := le_antisymm hxle hxge
    have hxi : x ∈ i.val := (wallFrame_spec C o ho i).1 ▸ (frame_axis_iff P x).mpr hxzero
    exact Set.disjoint_left.mp hij hxi hxj
  exact lt_of_le_of_ne (le_of_not_gt hnonpos) (Ne.symm (hn y hy))

/-- The entire other exterior is strictly on the original C side of this wall. -/
theorem wallOutside_other_positive (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C) (hij : i ≠ j)
    (y : ℍ) (hy : y ∈ wallOutside C o ho j) :
    0 < ((wallFrame C o ho i)⁻¹ • y).re :=
  wallOutside_other_positive_of_disjoint C hc hconv o ho i j
    (boundaryWall_disjoint C hgeo i j hij) y hy

theorem wallOutside_pairwise_disjoint (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    Pairwise (fun i j => Disjoint (wallOutside C o ho i) (wallOutside C o ho j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hxi.not_gt (wallOutside_other_positive C hc hconv hgeo o ho i j hij x hxj)

theorem wallReflection_pingpong (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C) (hij : i ≠ j) :
    (fun x : ℍ => wallReflection C o ho i • x) '' wallOutside C o ho j ⊆ wallOutside C o ho i := by
  rintro _ ⟨x, hx, rfl⟩
  change ((wallFrame C o ho i)⁻¹ • (wallReflection C o ho i • x)).re < 0
  rw [wallReflection, reflectionLift_action, frameReflection_coordinate]
  exact neg_neg_of_pos (wallOutside_other_positive C hc hconv hgeo o ho i j hij x hx)

theorem wallReflection_interior (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) :
    (fun x : ℍ => wallReflection C o ho i • x) '' interior C ⊆ wallOutside C o ho i := by
  rintro _ ⟨x, hx, rfl⟩
  change ((wallFrame C o ho i)⁻¹ • (wallReflection C o ho i • x)).re < 0
  rw [wallReflection, reflectionLift_action, frameReflection_coordinate]
  exact neg_neg_of_pos (wall_interior_positive C hconv o ho i x hx)

end WP.Geometry.HyperbolicModel.ConvexDomain
