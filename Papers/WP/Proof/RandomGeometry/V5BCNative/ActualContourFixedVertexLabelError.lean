import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualContourLocalLabelBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourRawLabelSpace
import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.FiniteTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualSignedLabelSpliceNormalization

/-! The printed fixed-vertex signed label convention and the ordinary
edge convention differ only by a genuine adjacent cubic increment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common HeadBlob FirstCut CyclicReroot VertexRoot RawOrdinaryContour SideDevelopment
open Filter MeasureTheory Set WPQStarClassCoupling
open WP.V5.Brownian.BC.Geometry

private def finiteTraceLabelAt (c : Code) (T : AngleTree) (ℓ : ℝ) (p : List Bool) : ℝ :=
  ((traceFrom c (.finite T,ℓ) p).map Prod.snd).getD 0

private theorem finite_edge_label_parent_bound_aux (K : ℝ) (c : Code) (s : Shape)
    (x : Coordinates s) (p : List Bool) (b : Bool) (ℓ : ℝ)
    (hMoves : ∀ j : CubicIndex s, let ab := cubicAngles s x j
      |leftLabelIncrement ab.1 ab.2| ≤ K ∧ |rightLabelIncrement ab.1 ab.2| ≤ K)
    (hValid : (treeAfter (decode s x) (p ++ [b])).isSome) :
    |finiteTraceLabelAt c (decode s x) ℓ (p ++ [b]) -
      finiteTraceLabelAt c (decode s x) ℓ p| ≤ K := by
  induction s generalizing p ℓ with
  | nil =>
    cases p with
    | nil => cases hValid
    | cons a p =>
      have hNone : treeAfter (.nil : AngleTree) (a :: (p ++ [b])) = none := by
        simp only [treeAfter,List.foldl_cons,Option.bind_some,treeChild]
        rw [List.foldl_fixed' (fun _ => rfl)]
      change (treeAfter (.nil : AngleTree) (a :: (p ++ [b]))).isSome at hValid
      rw [hNone] at hValid
      contradiction
  | node u L R ihL ihR =>
    cases u
    let ab := firstAngles L R x
    let XL := leftCoordinates L R x
    let XR := rightCoordinates L R x
    have hRoot : |leftLabelIncrement ab.1 ab.2| ≤ K ∧ |rightLabelIncrement ab.1 ab.2| ≤ K :=
      hMoves (.inl ())
    cases p with
    | nil =>
      cases b
      · change |ℓ + leftLabelIncrement ab.1 ab.2 - ℓ| ≤ K
        rw [add_sub_cancel_left]
        exact hRoot.1
      · change |ℓ + rightLabelIncrement ab.1 ab.2 - ℓ| ≤ K
        rw [add_sub_cancel_left]
        exact hRoot.2
    | cons a p =>
      cases a
      · exact ihL XL p (ℓ + leftLabelIncrement ab.1 ab.2) (fun j => hMoves (.inr (.inl j))) hValid
      · exact ihR XR p (ℓ + rightLabelIncrement ab.1 ab.2) (fun j => hMoves (.inr (.inr j))) hValid

private theorem actual_edge_label_parent_bound (ε : ℝ) (hε : 0 < ε) (t : FiniteTree)
    (ht : t ∉ originalContourSmallAngleEvent ε) (p : List Bool) (b : Bool)
    (h : ValidAddress (.inl t) (p ++ [b])) :
    |((trace (.inl t) (p ++ [b])).map Prod.snd).getD 0 -
      ((trace (.inl t) p).map Prod.snd).getD 0| ≤ 2 * Real.log (Real.pi / (2 * ε)) := by
  apply finite_edge_label_parent_bound_aux _ (.inl t) t.1 t.2 p b 0
    (actual_cubic_label_increments_le_log ε hε t ht)
  change (traceFrom (.inl t) (.finite (decode t.1 t.2),0) (p ++ [b])).isSome at h
  rwa [traceFrom_finite_isSome] at h

private theorem finite_valid_opposite_visit_address (t : FiniteTree) (i : ℕ)
    (hi : i < (finiteContourOppositeVisits t).length) :
    ValidAddress (.inl t) (finiteOppositeVisitAt t i).1 := by
  let J : Fin (finiteContourOppositeVisits t).length := ⟨i,hi⟩
  let r := (J.cast (finiteContourOppositeVisits_length t)).rev
  have hQ := finiteContourOppositeVisits_get t r
  have hJ : r.rev.cast (finiteContourOppositeVisits_length t).symm = J := by
    apply Fin.ext
    simp [r,J]
  rw [hJ] at hQ
  have hAddr : (finiteOppositeVisitAt t i).1 = ((finiteContourEdgeVisits t).get r).1 := by
    unfold finiteOppositeVisitAt
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    have h := congrArg (Prod.fst : List Bool × Bool → List Bool) hQ
    exact h
  let z := (finiteContourEdgeVisits t).get r
  have hz : z ∈ contourEdgeVisits (decode t.1 t.2) := List.getElem_mem r.isLt
  have hMem : z ∈ (contourEdgeVisits (decode t.1 t.2)).filter (fun a => decide (a.1 = z.1)) := by
    simpa only [List.mem_filter,decide_true,and_true] using hz
  rw [contourEdgeVisits_filter_address] at hMem
  have hTree : (treeAfter (decode t.1 t.2) z.1).isSome := by
    by_contra! h
    simp [h] at hMem
  rw [hAddr]
  change (traceFrom (.inl t) (.finite (decode t.1 t.2),0) z.1).isSome
  rwa [traceFrom_finite_isSome]

private theorem tagParent_snoc (p : List Bool) (b : Bool) : tagParent (p ++ [b]) = some p := by
  cases p with
  | nil => rfl
  | cons a p =>
    change some (((a :: p) ++ [b]).dropLast) = some (a :: p)
    rw [List.dropLast_concat]

private theorem actual_parent_of_valid_visit (t : FiniteTree) (p : List Bool)
    (h : ValidAddress (.inl t) p) :
    match tagParent p with | none => True | some q => ValidAddress (.inl t) q := by
  induction p using List.reverseRecOn with
  | nil => trivial
  | append_singleton p b ih =>
    rw [tagParent_snoc]
    exact validAddress_of_snoc h

/-- At every actual opposite turn, the exact chosen parent-edge label
and previous ordinary visit agree up to one bounded original increment. -/
theorem actual_fixed_vertex_label_error_le_log (ε : ℝ) (hε : 0 < ε) (hCut : ε ≤ Real.pi / 2)
    (t : StrictFiniteTree 0) (ht : t.val ∉ originalContourSmallAngleEvent ε) (j : ℕ)
    (hj : j ≤ (finiteContourOppositeVisits t.val).length) :
    |fixedVertexContourLabel t j - actualOppositeContourEdgeLabel t (j - 1)| ≤
      2 * Real.log (Real.pi / (2 * ε)) := by
  have hK : 0 ≤ 2 * Real.log (Real.pi / (2 * ε)) := mul_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith)))
  cases j with
  | zero =>
    have hEntry : finiteOppositeVisitAt t.val 0 = ([],true) := by
      unfold finiteOppositeVisitAt
      rw [← List.head?_eq_getElem?]
      exact congrArg (fun a : Option (List Bool × Bool) => a.getD ([],true))
        (contourOppositeVisits_head_last _).1
    simp [fixedVertexContourLabel,actualOppositeContourEdgeLabel,hEntry,contourVisitStartTag,
      tagParent,contourCornerTag,trace,hK]
  | succ i =>
    have hi : i < (finiteContourOppositeVisits t.val).length := by omega
    let q := finiteOppositeVisitAt t.val i
    have hq : ValidAddress (.inl t.val) q.1 := finite_valid_opposite_visit_address t.val i hi
    let parent : Vertex (.inl t.val) := ⟨tagParent q.1,actual_parent_of_valid_visit t.val q.1 hq⟩
    let child : Vertex (.inl t.val) := ⟨some q.1,hq⟩
    have hRead := (finiteOriginIndexedSpineVertex_at_visit t hi parent child rfl rfl).2
    rw [fixedVertexContourLabel_eq_incoming,hRead]
    change |incomingLabel (.inl t.val) (if q.2 then child else parent) -
      ((trace (.inl t.val) q.1).map Prod.snd).getD 0| ≤ _
    by_cases hDir : q.2 = true
    · rw [ite_eq_left hDir]
      change |((trace (.inl t.val) q.1).map Prod.snd).getD 0 -
        ((trace (.inl t.val) q.1).map Prod.snd).getD 0| ≤ _
      simpa using hK
    · rw [ite_eq_right hDir]
      cases hP : q.1 using List.reverseRecOn with
      | nil =>
        simp [incomingLabel,parent,hP,tagParent,trace,hK]
      | append_singleton p b =>
        simp only [incomingLabel,parent,hP,tagParent_snoc,Option.bind_some]
        rw [abs_sub_comm]
        exact actual_edge_label_parent_bound ε hε t.val ht p b (hP ▸ hq)

/-- The exact fixed-vertex raw coding and ordinary edge coding differ
uniformly by one true signed move at the original one-quarter scale. -/
theorem actual_scaled_raw_and_ordinary_label_difference (n : ℕ)
    (ε : ℝ) (hε : 0 < ε) (hCut : ε ≤ Real.pi / 2)
    (t : StrictFiniteTree 0) (ht : t.val ∉ originalContourSmallAngleEvent ε) (s : I) :
    |(actualScaledLabels n t).eval s -
      ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * actualOrdinaryContourLabelValue t s| ≤
        ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (2 * Real.log (Real.pi / (2 * ε))) := by
  let x := ((finiteContourOppositeVisits t.val).length : ℝ) * (unitInterval.symm s : ℝ)
  have hScale : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by positivity
  have hK : 0 ≤ 2 * Real.log (Real.pi / (2 * ε)) := mul_nonneg (by norm_num)
    (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith)))
  by_cases h : (⌈x⌉₊ : ℝ) = x
  · rw [actualScaledLabels_eval_turn n t s h,← fixedVertexContourLabel_eq_incoming,
      ← mul_sub,abs_mul,abs_of_nonneg hScale]
    apply mul_le_mul_of_nonneg_left _ hScale
    have hJ : ⌈x⌉₊ ≤ (finiteContourOppositeVisits t.val).length := Nat.ceil_le.mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (unitInterval.symm s).property.2)
    exact actual_fixed_vertex_label_error_le_log ε hε hCut t ht _ hJ
  · rw [actualScaledLabels_eval_open n t s h,sub_self,abs_zero]
    exact mul_nonneg hScale hK

private def originalFixedVertexDelta (N : ℕ) (δ : ℝ) : Set (StrictFiniteTree 0) :=
  {t | ∀ s : I, |(actualScaledLabels N t).eval s -
    ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * actualOrdinaryContourLabelValue t s| ≤ δ}

/-- Exact fixed vertex and ordinary edge labels have negligible uniform
error under the original strict angle-zero finite probability. -/
theorem actual_fixed_vertex_contour_label_convention_probability :
    ∀ δ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      1 - η ≤ (strictFiniteBCTreeLaw (k + 1)).real (originalFixedVertexDelta (k + 1) δ) := by
  intro δ hδ η hη
  have hSmall := original_fixedSize_small_angle_vanishes.comp (tendsto_add_atTop_nat 1)
  have hRate := original_signed_label_cutoff_scale_vanishes.comp (tendsto_add_atTop_nat 1)
  filter_upwards [(tendsto_order.mp hSmall).2 η hη,(tendsto_order.mp hRate).2 δ hδ] with k ha hr
  let N := k + 1
  let μ := strictFiniteBCTreeLaw N
  have hProb := CriticalNormalization.actual_fixedSizeTreeMeasure_probability 0
    ⟨le_rfl,Real.pi_pos⟩ N (Nat.succ_pos _)
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp (by
      rw [strictFiniteBCTreeLaw_map_val N (Nat.succ_pos _)]
      exact hProb)
  let ε := originalContourAngleCutoff N
  let E : Set (StrictFiniteTree 0) := Subtype.val ⁻¹' originalContourSmallAngleEvent ε
  have hE : MeasurableSet E :=
    measurable_subtype_coe (measurableSet_originalContourSmallAngleEvent _)
  have hE' : μ.real E = (fixedSizeTreeMeasure 0 N).real (originalContourSmallAngleEvent ε) := by
    rw [measureReal_def,measureReal_def,← strictFiniteBCTreeLaw_map_val N (Nat.succ_pos _),
      Measure.map_apply measurable_subtype_coe (measurableSet_originalContourSmallAngleEvent _)]
  have hBad : μ.real E < η := hE'.trans_lt ha
  have hGood : 1 - η ≤ μ.real Eᶜ := by
    rw [measureReal_compl hE,probReal_univ]
    linarith
  refine hGood.trans (measureReal_mono ?_)
  intro t ht s
  have hε : 0 < ε := originalContourAngleCutoff_pos N
  have hCut : ε ≤ Real.pi / 2 := by
    unfold ε originalContourAngleCutoff
    have hRealN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_pos k
    have hCube : (2 : ℝ) ≤ ((N : ℝ) + 1)^3 := calc
      2 ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hCube
  have hValue := actual_scaled_raw_and_ordinary_label_difference N ε hε hCut t ht s
  calc
    _ ≤ _ := hValue
    _ ≤ (((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))) * (2 * (2 * Real.log (Real.pi / (2 * ε)))) := by
      have hLog : 0 ≤ Real.log (Real.pi / (2 * ε)) :=
        Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    _ ≤ δ := hr.le

end WP.V5.Brownian.BC
