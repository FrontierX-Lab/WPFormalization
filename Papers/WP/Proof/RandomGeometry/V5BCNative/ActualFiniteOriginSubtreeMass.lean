import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginCornerFrames
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningDevelopedRegions

/-! Exact sums of the original horocycle arc widths along the finite
address tree, counting each actual triangle and no discarded stem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead WP.V5.Brownian.BC.Geometry

def finiteRawOriginCornerWidth {t : FiniteTree} (v : Vertex (.inl t)) (j : Fin 3) : ℝ :=
  rawOriginCornerWidth (vertexLambdas (.inl t) v) j

theorem finite_raw_origin_corner_width_pos (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (j : Fin 3) : 0 < finiteRawOriginCornerWidth v j := by
  have hL := vertexLambdas_positive (.inl t.val) t.property v
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  fin_cases j <;>
    norm_num [finiteRawOriginCornerWidth,rawOriginCornerWidth,cubicOriginHeight,horocycleData] <;>
    positivity

private theorem finite_raw_origin_leaf_width (t : FiniteTree) (v : Vertex (.inl t))
    (h : IsLeaf (.inl t) v) (j : Fin 2) :
    finiteRawOriginCornerWidth v (Fin.castSucc j) = Real.sqrt 2 / incomingLambda (.inl t) v := by
  change vertexAngles (.inl t) v = none at h
  have hp : incomingLambda (.inl t) v ≠ 0 := (Real.exp_pos _).ne'
  fin_cases j <;>
    norm_num [finiteRawOriginCornerWidth,rawOriginCornerWidth,cubicOriginHeight,horocycleData,
      vertexLambdas,h,Fin.castSucc] <;>
    field_simp [hp]

theorem finite_raw_origin_leaf_sum (t : FiniteTree) (v : Vertex (.inl t))
    (h : IsLeaf (.inl t) v) : vertexOriginLength (.inl t) v =
      finiteRawOriginCornerWidth v 0 + finiteRawOriginCornerWidth v 1 := by
  have h0 := finite_raw_origin_leaf_width t v h (0 : Fin 2)
  have h1 := finite_raw_origin_leaf_width t v h (1 : Fin 2)
  change finiteRawOriginCornerWidth v 0 = _ at h0
  change finiteRawOriginCornerWidth v 1 = _ at h1
  change vertexAngles (.inl t) v = none at h
  rw [h0,h1,vertexOriginLength,h]
  unfold foldedLeafOriginLength
  ring

theorem finite_raw_origin_cubic_sum (t : StrictFiniteTree 0) (v : Vertex (.inl t.val))
    (h : ¬IsLeaf (.inl t.val) v) : vertexOriginLength (.inl t.val) v =
      finiteRawOriginCornerWidth v 0 + finiteRawOriginCornerWidth v 1 +
        finiteRawOriginCornerWidth v 2 := by
  let L := vertexLambdas (.inl t.val) v
  have hL := vertexLambdas_positive (.inl t.val) t.property v
  have h0 := (hL 0).ne'
  have h1 := (hL 1).ne'
  have h2 := (hL 2).ne'
  unfold IsLeaf at h
  cases he : vertexAngles (.inl t.val) v with
  | none => exact (h he).elim
  | some ab =>
    unfold vertexOriginLength
    rw [he]
    change cubicOriginLength L = _
    change cubicOriginLength L =
      rawOriginCornerWidth L 0 + rawOriginCornerWidth L 1 + rawOriginCornerWidth L 2
    have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ) < 2)).ne'
    unfold cubicOriginLength rawOriginCornerWidth
    norm_num [cubicOriginHeight,horocycleData]
    field_simp [h0,h1,h2,hn]
    ring

def finiteOriginDescendant {t : FiniteTree} (p : List Bool) (v : Vertex (.inl t)) : Prop :=
  ∃ q : List Bool, v.val = some (p ++ q)

theorem finite_origin_descendant_leaf_eq (t : FiniteTree) (p : List Bool)
    (hp : ValidAddress (.inl t) p) (h : IsLeaf (.inl t) (addressVertex (.inl t) p hp))
    (w : Vertex (.inl t)) :
    finiteOriginDescendant p w ↔ w = addressVertex (.inl t) p hp := by
  constructor
  · rintro ⟨q,hq⟩
    by_cases hq₀ : q = []
    · apply Subtype.ext
      change w.val = some p
      simpa [hq₀] using hq
    · have hqValid : ValidAddress (.inl t) (p++q) := by simpa [hq] using w.property
      exact (no_extension_of_terminal hp h q hq₀ hqValid).elim
  · rintro rfl
    exact ⟨[],by simp [addressVertex]⟩

theorem finite_origin_vertex_width_pos (t : StrictFiniteTree 0) (v : Vertex (.inl t.val)) :
    0 < vertexOriginLength (.inl t.val) v := by
  by_cases h : IsLeaf (.inl t.val) v
  · rw [finite_raw_origin_leaf_sum t.val v h]
    exact add_pos (finite_raw_origin_corner_width_pos t v _)
      (finite_raw_origin_corner_width_pos t v _)
  · rw [finite_raw_origin_cubic_sum t v h]
    exact add_pos (add_pos (finite_raw_origin_corner_width_pos t v _)
      (finite_raw_origin_corner_width_pos t v _)) (finite_raw_origin_corner_width_pos t v _)

/-- Sum the actual corner weights in the subtree below an original address. -/
def finiteRawOriginSubtreeMass (t : FiniteTree) [Fintype (Vertex (.inl t))] (p : List Bool) : ℝ :=
  by
    classical
    exact ∑ v : Vertex (.inl t),
      if finiteOriginDescendant p v then vertexOriginLength (.inl t) v else 0

private theorem origin_descendant_child_disjoint {t : FiniteTree} (p : List Bool)
    (v : Vertex (.inl t)) :
    ¬ (finiteOriginDescendant (p++[false]) v ∧ finiteOriginDescendant (p++[true]) v) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have h := Option.some.inj (ha.symm.trans hb)
  rw [List.append_assoc,List.append_assoc] at h
  have he := List.append_cancel_left h
  cases he

theorem origin_descendant_partition {t : FiniteTree} (p : List Bool)
    (v w : Vertex (.inl t)) (hv : v.val = some p) :
    finiteOriginDescendant p w ↔
      w = v ∨ finiteOriginDescendant (p++[false]) w ∨ finiteOriginDescendant (p++[true]) w := by
  constructor
  · rintro ⟨q,hq⟩
    cases q with
    | nil => exact Or.inl (Subtype.ext (by simpa [hv] using hq))
    | cons b q =>
      cases b
      · exact Or.inr (Or.inl ⟨q,by simpa [List.append_assoc] using hq⟩)
      · exact Or.inr (Or.inr ⟨q,by simpa [List.append_assoc] using hq⟩)
  · rintro (rfl | ⟨q,hq⟩ | ⟨q,hq⟩)
    · exact ⟨[],by simpa using hv⟩
    · exact ⟨false::q,by simpa [List.append_assoc] using hq⟩
    · exact ⟨true::q,by simpa [List.append_assoc] using hq⟩

private theorem not_origin_child_of_same_address {t : FiniteTree} (p : List Bool)
    (v : Vertex (.inl t)) (hv : v.val = some p) (b : Bool) :
    ¬finiteOriginDescendant (p++[b]) v := by
  rintro ⟨q,hq⟩
  rw [hv] at hq
  have he := congrArg List.length (Option.some.inj hq)
  simp only [List.length_append,List.length_cons,List.length_nil] at he
  omega

theorem finite_raw_origin_subtree_mass_split (t : FiniteTree) [Fintype (Vertex (.inl t))]
    (p : List Bool) (v : Vertex (.inl t)) (hv : v.val = some p) :
    finiteRawOriginSubtreeMass t p = vertexOriginLength (.inl t) v +
      finiteRawOriginSubtreeMass t (p++[false]) + finiteRawOriginSubtreeMass t (p++[true]) := by
  classical
  unfold finiteRawOriginSubtreeMass
  have he (w : Vertex (.inl t)) :
      (if finiteOriginDescendant p w then vertexOriginLength (.inl t) w else 0) =
      (if w = v then vertexOriginLength (.inl t) w else 0) +
      (if finiteOriginDescendant (p++[false]) w then vertexOriginLength (.inl t) w else 0) +
      (if finiteOriginDescendant (p++[true]) w then vertexOriginLength (.inl t) w else 0) := by
    rw [origin_descendant_partition p v w hv]
    by_cases H : w = v
    · subst w
      simp [not_origin_child_of_same_address p v hv]
    · by_cases hL : finiteOriginDescendant (p++[false]) w
      · have hR : ¬finiteOriginDescendant (p++[true]) w :=
          fun h => origin_descendant_child_disjoint p w ⟨hL,h⟩
        simp [H,hL,hR]
      · by_cases hR : finiteOriginDescendant (p++[true]) w <;> simp [H,hL,hR]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp

theorem finite_raw_origin_subtree_mass_leaf (t : FiniteTree) [Fintype (Vertex (.inl t))]
    (p : List Bool) (hp : ValidAddress (.inl t) p)
    (h : IsLeaf (.inl t) (addressVertex (.inl t) p hp)) :
    finiteRawOriginSubtreeMass t p = vertexOriginLength (.inl t) (addressVertex (.inl t) p hp) := by
  classical
  unfold finiteRawOriginSubtreeMass
  simp_rw [finite_origin_descendant_leaf_eq t p hp h]
  simp

theorem finite_raw_origin_subtree_mass_nonneg (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] (p : List Bool) :
    0 ≤ finiteRawOriginSubtreeMass t.val p := by
  classical
  unfold finiteRawOriginSubtreeMass
  exact Finset.sum_nonneg (fun v _ => by split_ifs
    <;> first | exact (finite_origin_vertex_width_pos t v).le | exact le_rfl)

theorem finite_origin_scale_eq_root_add_subtree (t : FiniteTree) [Fintype (Vertex (.inl t))] :
    finiteOriginScale t = vertexOriginLength (.inl t) (rootVertex (.inl t)) +
      finiteRawOriginSubtreeMass t [] := by
  classical
  unfold finiteOriginScale finiteRawOriginSubtreeMass
  have he (v : Vertex (.inl t)) : vertexOriginLength (.inl t) v =
      (if v = rootVertex (.inl t) then vertexOriginLength (.inl t) v else 0) +
        (if finiteOriginDescendant [] v then vertexOriginLength (.inl t) v else 0) := by
    cases hv : v.val with
    | none =>
      have r : v = rootVertex (.inl t) := Subtype.ext hv
      simp [r,finiteOriginDescendant,rootVertex]
    | some p =>
      have hroot : v ≠ rootVertex (.inl t) := by
        intro h
        rw [h] at hv
        cases hv
      have hDesc : finiteOriginDescendant [] v := ⟨p,by simpa using hv⟩
      simp [hroot,hDesc]
  calc
    _ = ∑ v, ((if v = rootVertex (.inl t) then vertexOriginLength (.inl t) v else 0) +
        (if finiteOriginDescendant [] v then vertexOriginLength (.inl t) v else 0)) :=
      Finset.sum_congr rfl (fun v _ => he v)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

end WP.V5.Brownian.BC.FiniteForestGeometry
