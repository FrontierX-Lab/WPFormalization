import Papers.WP.Proof.Topology.FiniteNativeGraphQuotient
import Papers.WP.Proof.Topology.RationalCircleHomology
import Mathlib.Topology.Piecewise

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set unitInterval _root_.Topology
open CategoryTheory CategoryTheory.Limits

namespace WP.Topology.RationalNativeGraph

lemma cut_left_clopen : IsClopen {t : CutInterval | (t.val : ℝ) < 1 / 2} := by
  have he : {t : CutInterval | (t.val : ℝ) < 1 / 2} =
      {t : CutInterval | (t.val : ℝ) ≤ 1 / 2} := by
    ext t
    exact lt_iff_le_and_ne.trans (and_iff_left t.property)
  constructor
  · rw [he]
    exact isClosed_le (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

def slide (a : I) (t : CutInterval) : I :=
  if ht : (t.val : ℝ) < 1 / 2 then
    ⟨(1 - (a : ℝ)) * (t.val : ℝ), by
      exact mul_nonneg (sub_nonneg.mpr a.property.2) t.val.property.1, by
      have hm := mul_nonneg a.property.1 t.val.property.1
      nlinarith [t.val.property.2]⟩
  else
    ⟨(a : ℝ) + (1 - (a : ℝ)) * (t.val : ℝ), by
      have hm := mul_nonneg (sub_nonneg.mpr a.property.2) t.val.property.1
      nlinarith [a.property.1], by
      have hm := mul_nonneg (sub_nonneg.mpr a.property.2)
        (sub_nonneg.mpr t.val.property.2)
      nlinarith⟩

lemma slide_value (a : I) (t : CutInterval) : (slide a t : ℝ) =
    if (t.val : ℝ) < 1 / 2 then (1 - (a : ℝ)) * (t.val : ℝ)
    else (a : ℝ) + (1 - (a : ℝ)) * (t.val : ℝ) := by
  unfold slide
  split_ifs <;> rfl

lemma slide_ne_half (a : I) (t : CutInterval) : (slide a t : ℝ) ≠ 1 / 2 := by
  dsimp only [slide]
  split_ifs with ht
  · have hm := mul_nonneg a.property.1 t.val.property.1
    change (1 - (a : ℝ)) * (t.val : ℝ) ≠ 1 / 2
    nlinarith
  · have hgt : (1 / 2 : ℝ) < t.val := lt_of_le_of_ne (le_of_not_gt ht) t.property.symm
    have hm := mul_nonneg a.property.1 (sub_nonneg.mpr t.val.property.2)
    change (a : ℝ) + (1 - (a : ℝ)) * (t.val : ℝ) ≠ 1 / 2
    nlinarith

@[simp] lemma slide_zero (t : CutInterval) : slide 0 t = t.val := by
  apply Subtype.ext
  dsimp only [slide]
  split_ifs <;> simp

lemma slide_one (t : CutInterval) :
    slide 1 t = if (t.val : ℝ) < 1 / 2 then 0 else 1 := by
  apply Subtype.ext
  dsimp only [slide]
  split_ifs <;> simp

@[simp] lemma slide_endpoint_zero (a : I) (t : CutInterval) (ht : t.val = 0) :
    slide a t = 0 := by
  apply Subtype.ext
  rw [slide_value]
  simp [ht]

@[simp] lemma slide_endpoint_one (a : I) (t : CutInterval) (ht : t.val = 1) :
    slide a t = 1 := by
  apply Subtype.ext
  rw [slide_value]
  norm_num [ht]

lemma continuous_slide : Continuous (fun p : I × CutInterval => slide p.1 p.2) := by
  have hc : Continuous (fun p : I × CutInterval =>
      if (p.2.val : ℝ) < 1 / 2 then (1 - (p.1 : ℝ)) * (p.2.val : ℝ)
      else (p.1 : ℝ) + (1 - (p.1 : ℝ)) * (p.2.val : ℝ)) := by
    apply Continuous.if
    · have hs : IsClopen {p : I × CutInterval | (p.2.val : ℝ) < 1 / 2} :=
        cut_left_clopen.preimage continuous_snd
      intro x hx
      exact (Set.eq_empty_iff_forall_notMem.mp hs.frontier_eq x hx).elim
    · fun_prop
    · fun_prop
  have he : (fun p : I × CutInterval => (slide p.1 p.2 : ℝ)) =
      (fun p : I × CutInterval =>
        if (p.2.val : ℝ) < 1 / 2 then (1 - (p.1 : ℝ)) * (p.2.val : ℝ)
        else (p.1 : ℝ) + (1 - (p.1 : ℝ)) * (p.2.val : ℝ)) := by
    funext p
    exact slide_value p.1 p.2
  have hr : Continuous (fun p : I × CutInterval => (slide p.1 p.2 : ℝ)) := he.symm ▸ hc
  exact hr.subtype_mk _

abbrev PuncturedInterval := {t : Ioo (0 : ℝ) 1 // t.val ≠ 1 / 2}

def punctureCode (t : PuncturedInterval) : Fin 2 := if t.val.val < 1 / 2 then 0 else 1

def puncturePoint (i : Fin 2) : PuncturedInterval :=
  if i = 0 then ⟨⟨1 / 4, by norm_num, by norm_num⟩, by norm_num⟩
  else ⟨⟨3 / 4, by norm_num, by norm_num⟩, by norm_num⟩

lemma puncture_left_clopen : IsClopen {t : PuncturedInterval | t.val.val < 1 / 2} := by
  have he : {t : PuncturedInterval | t.val.val < 1 / 2} =
      {t : PuncturedInterval | t.val.val ≤ 1 / 2} := by
    ext t
    exact lt_iff_le_and_ne.trans (and_iff_left t.property)
  constructor
  · rw [he]
    exact isClosed_le (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) continuous_const

lemma continuous_punctureCode : Continuous punctureCode := by
  apply Continuous.if
  · intro t ht
    exact (Set.eq_empty_iff_forall_notMem.mp puncture_left_clopen.frontier_eq t ht).elim
  · exact continuous_const
  · exact continuous_const

lemma continuous_puncturePoint : Continuous puncturePoint := continuous_of_discreteTopology

@[simp] lemma punctureCode_point (i : Fin 2) : punctureCode (puncturePoint i) = i := by
  fin_cases i <;> norm_num [punctureCode, puncturePoint]

def punctureContraction (a : I) (t : PuncturedInterval) : PuncturedInterval :=
  ⟨⟨(1 - (a : ℝ)) * t.val.val + (a : ℝ) * (puncturePoint (punctureCode t)).val.val, by
    simpa only [smul_eq_mul] using
      (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1) t.val.property
        (puncturePoint (punctureCode t)).val.property
        (a := 1 - (a : ℝ)) (b := (a : ℝ))
        (sub_nonneg.mpr a.property.2) a.property.1 (by ring)⟩, by
    by_cases ht : t.val.val < 1 / 2
    · have hp : (puncturePoint (punctureCode t)).val.val < 1 / 2 := by
        norm_num [puncturePoint, punctureCode, ht]
      have h := (convex_Iio (𝕜 := ℝ) (1 / 2 : ℝ)) ht hp
        (a := 1 - (a : ℝ)) (b := (a : ℝ))
        (sub_nonneg.mpr a.property.2) a.property.1 (by ring)
      exact (show (1 - (a : ℝ)) * t.val.val +
        (a : ℝ) * (puncturePoint (punctureCode t)).val.val < 1 / 2 from h).ne
    · have hgt : (1 / 2 : ℝ) < t.val.val :=
        lt_of_le_of_ne (le_of_not_gt ht) t.property.symm
      have hp : (1 / 2 : ℝ) < (puncturePoint (punctureCode t)).val.val := by
        norm_num [puncturePoint, punctureCode, ht]
      have h := (convex_Ioi (𝕜 := ℝ) (1 / 2 : ℝ)) hgt hp
        (a := 1 - (a : ℝ)) (b := (a : ℝ))
        (sub_nonneg.mpr a.property.2) a.property.1 (by ring)
      exact (show (1 / 2 : ℝ) < (1 - (a : ℝ)) * t.val.val +
        (a : ℝ) * (puncturePoint (punctureCode t)).val.val from h).ne'⟩

lemma continuous_punctureContraction :
    Continuous (fun p : I × PuncturedInterval => punctureContraction p.1 p.2) := by
  have hp : Continuous (fun p : I × PuncturedInterval =>
      (puncturePoint (punctureCode p.2)).val.val) :=
    (continuous_puncturePoint.comp (continuous_punctureCode.comp continuous_snd)).subtype_val
      |>.subtype_val
  exact (((continuous_const.sub continuous_fst.subtype_val).mul
    continuous_snd.subtype_val.subtype_val).add
      (continuous_fst.subtype_val.mul hp)).subtype_mk _ |>.subtype_mk _

@[simp] lemma punctureContraction_zero (t : PuncturedInterval) :
    punctureContraction 0 t = t := by
  apply Subtype.ext
  apply Subtype.ext
  simp [punctureContraction]

@[simp] lemma punctureContraction_one (t : PuncturedInterval) :
    punctureContraction 1 t = puncturePoint (punctureCode t) := by
  apply Subtype.ext
  apply Subtype.ext
  simp [punctureContraction]

def puncturedHomotopyEquiv : ContinuousMap.HomotopyEquiv PuncturedInterval (Fin 2) where
  toFun := ⟨punctureCode, continuous_punctureCode⟩
  invFun := ⟨puncturePoint, continuous_puncturePoint⟩
  left_inv := ⟨(show ContinuousMap.Homotopy (ContinuousMap.id PuncturedInterval)
      ((⟨puncturePoint, continuous_puncturePoint⟩ : C(Fin 2, PuncturedInterval)).comp
        ⟨punctureCode, continuous_punctureCode⟩) from
    { toFun := fun p => punctureContraction p.1 p.2
      continuous_toFun := continuous_punctureContraction
      map_zero_left := punctureContraction_zero
      map_one_left := punctureContraction_one }).symm⟩
  right_inv := by
    have he : (⟨punctureCode, continuous_punctureCode⟩ : C(PuncturedInterval, Fin 2)).comp
        ⟨puncturePoint, continuous_puncturePoint⟩ = ContinuousMap.id (Fin 2) := by
      apply ContinuousMap.ext
      intro i
      exact punctureCode_point i
    rw [he]

variable {X V J : Type} [TopologicalSpace X] (d : Data X V J)

def endpointCode : CutParameters (V := V) (J := J) → V :=
  Sum.elim id (fun p => if (p.2.val : ℝ) < 1 / 2 then start d p.1 else finish d p.1)

lemma endpointCode_arc_vertex (j : J) (t : CutInterval) (k : V)
    (he : arc d j t.val = vertex d k) : endpointCode d (.inr (j, t)) = k := by
  have hm : arc d j t.val ∈ vertexSet d := ⟨k, he.symm⟩
  rcases (arc_mem_vertexSet_iff d j t.val).mp hm with ht | ht
  · have hv : start d j = k := space_vertex_injective d (by rw [start_value, ← ht]; exact he)
    simp only [endpointCode, Sum.elim_inr, ht, Set.Icc.coe_zero]
    norm_num [hv]
  · have hv : finish d j = k := space_vertex_injective d (by rw [finish_value, ← ht]; exact he)
    simp only [endpointCode, Sum.elim_inr, ht, Set.Icc.coe_one]
    norm_num [hv]

variable [TopologicalSpace V] [DiscreteTopology V]
variable [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J] [T2Space X]

omit [DiscreteTopology V] [Finite V] [Finite J] [T2Space X] in
lemma continuous_endpointCode : Continuous (endpointCode d) := by
  apply continuous_sumElim.mpr
  refine ⟨continuous_id, continuous_prod_of_discrete_left.mpr (fun j => ?_)⟩
  change Continuous (fun t : CutInterval =>
    if (t.val : ℝ) < 1 / 2 then start d j else finish d j)
  apply Continuous.if
  · intro x hx
    simp only [cut_left_clopen.frontier_eq, mem_empty_iff_false] at hx
  · exact continuous_const
  · exact continuous_const

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma endpointCode_fibers (p q : CutParameters (V := V) (J := J))
    (he : starParameterMap d p = starParameterMap d q) : endpointCode d p = endpointCode d q := by
  have h := congrArg Subtype.val he
  rcases p with k | ⟨j, t⟩ <;> rcases q with l | ⟨i, s⟩
  · exact space_vertex_injective d h
  · exact (endpointCode_arc_vertex d i s k h.symm).symm
  · exact endpointCode_arc_vertex d j t l h
  · by_cases hv : arc d i s.val ∈ vertexSet d
    · obtain ⟨k, hk⟩ := hv
      exact (endpointCode_arc_vertex d j t k (h.trans hk.symm)).trans
        (endpointCode_arc_vertex d i s k hk.symm).symm
    · have hs := (arc_mem_edges_iff d i s.val).mp hv
      have hh := d.fibers j i t.val s.val hs.1 hs.2 (congrArg Subtype.val h)
      have ht : t = s := Subtype.ext hh.2
      cases hh.1
      cases ht
      rfl

def starRetraction : stars d → V :=
  descend (starParameterMap d) (starParameterMap_surjective d)
    (endpointCode d) (endpointCode_fibers d)

lemma continuous_starRetraction : Continuous (starRetraction d) :=
  continuous_descend (starParameterMap d) (starParameterMap_quotient d)
    (endpointCode d) (endpointCode_fibers d) (continuous_endpointCode d)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starRetraction_parameter (p : CutParameters (V := V) (J := J)) :
    starRetraction d (starParameterMap d p) = endpointCode d p :=
  descend_comp _ _ _ _ p

def vertexInStars (k : V) : stars d := ⟨vertex d k, vertex_not_midpoint d k⟩

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starRetraction_vertex (k : V) : starRetraction d (vertexInStars d k) = k := by
  change starRetraction d (starParameterMap d (.inl k)) = k
  exact starRetraction_parameter d (.inl k)

def slideLift (a : I) : CutParameters (V := V) (J := J) → stars d :=
  Sum.elim (vertexInStars d) (fun p =>
    ⟨arc d p.1 (slide a p.2), (arc_mem_stars_iff d p.1 _).mpr (slide_ne_half a p.2)⟩)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma slideLift_zero (p : CutParameters (V := V) (J := J)) :
    slideLift d 0 p = starParameterMap d p := by
  cases p with
  | inl k => rfl
  | inr p =>
    apply Subtype.ext
    change arc d p.1 (slide 0 p.2) = (starParameterMap d (.inr p)).val
    rw [slide_zero, starParameterMap_arc]

omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J]
  [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma slideLift_one (p : CutParameters (V := V) (J := J)) :
    slideLift d 1 p = vertexInStars d (endpointCode d p) := by
  cases p with
  | inl k => rfl
  | inr p =>
    apply Subtype.ext
    change arc d p.1 (slide 1 p.2) = vertex d
      (if (p.2.val : ℝ) < 1 / 2 then start d p.1 else finish d p.1)
    rw [slide_one]
    split_ifs with h
    · exact (start_value d p.1).symm
    · exact (finish_value d p.1).symm

omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J]
  [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma slideLift_arc_vertex (a : I) (j : J) (t : CutInterval) (k : V)
    (he : arc d j t.val = vertex d k) : slideLift d a (.inr (j, t)) = vertexInStars d k := by
  apply Subtype.ext
  change arc d j (slide a t) = vertex d k
  have hm : arc d j t.val ∈ vertexSet d := ⟨k, he.symm⟩
  rcases (arc_mem_vertexSet_iff d j t.val).mp hm with ht | ht
  · rw [slide_endpoint_zero a t ht, ← ht]
    exact he
  · rw [slide_endpoint_one a t ht, ← ht]
    exact he

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma slideLift_fibers (a : I) (p q : CutParameters (V := V) (J := J))
    (he : starParameterMap d p = starParameterMap d q) : slideLift d a p = slideLift d a q := by
  have h := congrArg Subtype.val he
  rcases p with k | ⟨j, t⟩ <;> rcases q with l | ⟨i, s⟩
  · have hk := space_vertex_injective d h
    cases hk
    rfl
  · exact (slideLift_arc_vertex d a i s k h.symm).symm
  · exact slideLift_arc_vertex d a j t l h
  · by_cases hv : arc d i s.val ∈ vertexSet d
    · obtain ⟨k, hk⟩ := hv
      exact (slideLift_arc_vertex d a j t k (h.trans hk.symm)).trans
        (slideLift_arc_vertex d a i s k hk.symm).symm
    · have hs := (arc_mem_edges_iff d i s.val).mp hv
      have hh := d.fibers j i t.val s.val hs.1 hs.2 (congrArg Subtype.val h)
      have ht : t = s := Subtype.ext hh.2
      cases hh.1
      cases ht
      rfl

omit [Finite V] [Finite J] [T2Space X] in
lemma continuous_slideLift :
    Continuous (fun p : I × CutParameters (V := V) (J := J) => slideLift d p.1 p.2) := by
  let e : I × (V ⊕ (J × CutInterval)) ≃ₜ (I × V) ⊕ (I × (J × CutInterval)) :=
    Homeomorph.prodSumDistrib
  apply e.symm.isQuotientMap.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  constructor
  · change Continuous (fun p : I × V => vertexInStars d p.2)
    exact ((continuous_vertex d).comp continuous_snd).subtype_mk _
  · change Continuous (fun p : I × (J × CutInterval) =>
      (⟨arc d p.2.1 (slide p.1 p.2.2), _⟩ : stars d))
    apply Continuous.subtype_mk
    have hc : Continuous (fun p : J × (I × CutInterval) =>
        arc d p.1 (slide p.2.1 p.2.2)) :=
      continuous_prod_of_discrete_left.mpr (fun j =>
        (continuous_arc d j).comp continuous_slide)
    exact hc.comp (show Continuous (fun p : I × (J × CutInterval) =>
      (p.2.1, (p.1, p.2.2))) by fun_prop)

def starProductMap : I × CutParameters (V := V) (J := J) → I × stars d :=
  Prod.map id (starParameterMap d)

lemma starProductMap_proper : IsProperMap (starProductMap d) :=
  isProperMap_id.prodMap (starParameterMap_proper d)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma starProductMap_surjective : Function.Surjective (starProductMap d) :=
  Function.Surjective.prodMap Function.surjective_id (starParameterMap_surjective d)

lemma starProductMap_quotient : IsQuotientMap (starProductMap d) :=
  (starProductMap_proper d).isClosedMap.isQuotientMap
    (starProductMap_proper d).continuous (starProductMap_surjective d)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma product_slide_fibers (p q : I × CutParameters (V := V) (J := J))
    (he : starProductMap d p = starProductMap d q) :
    slideLift d p.1 p.2 = slideLift d q.1 q.2 := by
  have ht : p.1 = q.1 := congrArg (fun x : I × stars d => x.1) he
  have hp : starParameterMap d p.2 = starParameterMap d q.2 :=
    congrArg (fun x : I × stars d => x.2) he
  rw [ht]
  exact slideLift_fibers d q.1 p.2 q.2 hp

def starContraction : I × stars d → stars d :=
  descend (starProductMap d) (starProductMap_surjective d)
    (fun p => slideLift d p.1 p.2) (product_slide_fibers d)

lemma continuous_starContraction : Continuous (starContraction d) :=
  continuous_descend (starProductMap d) (starProductMap_quotient d)
    (fun p => slideLift d p.1 p.2) (product_slide_fibers d) (continuous_slideLift d)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
lemma starContraction_parameter (a : I) (p : CutParameters (V := V) (J := J)) :
    starContraction d (a, starParameterMap d p) = slideLift d a p :=
  descend_comp _ _ _ _ (a, p)

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starContraction_zero (x : stars d) : starContraction d (0, x) = x := by
  obtain ⟨p, rfl⟩ := starParameterMap_surjective d x
  rw [starContraction_parameter, slideLift_zero]

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starContraction_one (x : stars d) :
    starContraction d (1, x) = vertexInStars d (starRetraction d x) := by
  obtain ⟨p, rfl⟩ := starParameterMap_surjective d x
  rw [starContraction_parameter, slideLift_one, starRetraction_parameter]

omit [DiscreteTopology V] [DiscreteTopology J] [Finite V] [Finite J] [T2Space X] in
@[simp] lemma starContraction_vertex (a : I) (k : V) :
    starContraction d (a, vertexInStars d k) = vertexInStars d k := by
  change starContraction d (a, starParameterMap d (.inl k)) = _
  exact starContraction_parameter d a (.inl k)

/-- Actual star retraction, with a genuine quotient-product homotopy fixing each vertex. -/
def starsHomotopyEquiv : ContinuousMap.HomotopyEquiv (stars d) V where
  toFun := ⟨starRetraction d, continuous_starRetraction d⟩
  invFun := ⟨vertexInStars d, (continuous_vertex d).subtype_mk _⟩
  left_inv := ⟨(show ContinuousMap.Homotopy (ContinuousMap.id (stars d))
    ((⟨vertexInStars d, (continuous_vertex d).subtype_mk _⟩ : C(V, stars d)).comp
      ⟨starRetraction d, continuous_starRetraction d⟩) from
    { toFun := starContraction d
      continuous_toFun := continuous_starContraction d
      map_zero_left := starContraction_zero d
      map_one_left := starContraction_one d }).symm⟩
  right_inv := by
    have he : (⟨starRetraction d, continuous_starRetraction d⟩ : C(stars d, V)).comp
        ⟨vertexInStars d, (continuous_vertex d).subtype_mk _⟩ = ContinuousMap.id V := by
      ext k
      exact starRetraction_vertex d k
    rw [he]

def overlapAsEdges : ↥(stars d ∩ edges d) ≃ₜ {x : edges d // x.val ∈ stars d} where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def overlapHomeomorph : ↥(stars d ∩ edges d) ≃ₜ J × PuncturedInterval := by
  let e : {p : J × Ioo (0 : ℝ) 1 // p.2.val ≠ 1 / 2} ≃ₜ
      {x : edges d // x.val ∈ stars d} :=
    (openEdgesHomeomorph d).subtype (fun p => by
      rw [openEdgesHomeomorph_value]
      exact (arc_mem_stars_iff d p.1 ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩).symm)
  exact ((overlapAsEdges d).trans e.symm).trans
    (productSubtypeRight (fun t : Ioo (0 : ℝ) 1 => t.val ≠ 1 / 2))

@[simp] lemma overlapHomeomorph_symm_value (p : J × PuncturedInterval) :
    ((overlapHomeomorph d).symm p).val = arc d p.1
      ⟨p.2.val.val, p.2.val.property.1.le, p.2.val.property.2.le⟩ := rfl

def intervalHomotopyEquiv : ContinuousMap.HomotopyEquiv (Ioo (0 : ℝ) 1) Unit := by
  let : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
  exact Classical.choice (ContractibleSpace.hequiv_unit (Ioo (0 : ℝ) 1))

def productIntervalHomotopyEquiv (K : Type) [TopologicalSpace K] :
    ContinuousMap.HomotopyEquiv (K × Ioo (0 : ℝ) 1) K :=
  ((ContinuousMap.HomotopyEquiv.refl K).prodCongr intervalHomotopyEquiv).trans
    (Homeomorph.prodUnique K Unit).toHomotopyEquiv

@[simp] lemma productIntervalHomotopyEquiv_apply (K : Type) [TopologicalSpace K]
    (p : K × Ioo (0 : ℝ) 1) : productIntervalHomotopyEquiv K p = p.1 := rfl

def edgesHomotopyEquiv : ContinuousMap.HomotopyEquiv (edges d) J :=
  (openEdgesHomeomorph d).symm.toHomotopyEquiv |>.trans (productIntervalHomotopyEquiv J)

def overlapHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥(stars d ∩ edges d) (J × Fin 2) :=
  (overlapHomeomorph d).toHomotopyEquiv |>.trans
    ((ContinuousMap.HomotopyEquiv.refl J).prodCongr puncturedHomotopyEquiv)

@[simp] lemma overlapHomotopyEquiv_apply (x : ↥(stars d ∩ edges d)) :
    overlapHomotopyEquiv d x =
      ((overlapHomeomorph d x).1, punctureCode (overlapHomeomorph d x).2) := rfl

def endpoint (p : J × Fin 2) : V := if p.2 = 0 then start d p.1 else finish d p.1

def overlapToStars (x : ↥(stars d ∩ edges d)) : stars d := ⟨x.val, x.property.1⟩
def overlapToEdges (x : ↥(stars d ∩ edges d)) : edges d := ⟨x.val, x.property.2⟩

lemma edges_overlap_code (x : ↥(stars d ∩ edges d)) :
    edgesHomotopyEquiv d (overlapToEdges d x) = (overlapHomotopyEquiv d x).1 := by
  obtain ⟨p, rfl⟩ := (overlapHomeomorph d).symm.surjective x
  have he : overlapToEdges d ((overlapHomeomorph d).symm p) =
      openEdgesHomeomorph d (p.1, p.2.val) := Subtype.ext rfl
  change ((openEdgesHomeomorph d).symm (overlapToEdges d _)).1 = _
  rw [he, Homeomorph.symm_apply_apply]
  change p.1 = ((overlapHomeomorph d ((overlapHomeomorph d).symm p)).1)
  rw [Homeomorph.apply_symm_apply]

lemma stars_overlap_code (x : ↥(stars d ∩ edges d)) :
    starsHomotopyEquiv d (overlapToStars d x) = endpoint d (overlapHomotopyEquiv d x) := by
  obtain ⟨p, rfl⟩ := (overlapHomeomorph d).symm.surjective x
  let t : CutInterval := ⟨⟨p.2.val.val, p.2.val.property.1.le, p.2.val.property.2.le⟩,
    p.2.property⟩
  have he : overlapToStars d ((overlapHomeomorph d).symm p) =
      starParameterMap d (.inr (p.1, t)) := Subtype.ext rfl
  change starRetraction d (overlapToStars d _) = _
  rw [he, starRetraction_parameter, overlapHomotopyEquiv_apply, Homeomorph.apply_symm_apply]
  change (if p.2.val.val < 1 / 2 then start d p.1 else finish d p.1) =
    if punctureCode p.2 = 0 then start d p.1 else finish d p.1
  simp [punctureCode]

end WP.Topology.RationalNativeGraph
