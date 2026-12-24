import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOppositeVisitReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOriginalVisitWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourPeriodClock

/-! Read and lift the actual marked orbit phases of the original indexed
opposite contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry

/-- The number of physical visits uses the same decoded finite code. -/
theorem finiteContourOppositeVisits_length_pos (t : FiniteTree) :
    0 < (finiteContourOppositeVisits t).length := by
  rw [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
  have h := t.1.numLeaves_pos
  omega

theorem finiteOppositeVisitAt_mem {t : FiniteTree} {i : ℕ}
    (hi : i < (finiteContourOppositeVisits t).length) :
    finiteOppositeVisitAt t i ∈ finiteContourOppositeVisits t := by
  simpa only [finiteOppositeVisitAt,List.getElem?_eq_getElem hi,Option.getD_some] using
    List.getElem_mem hi

/-- At all actual indices two equal direction/address tags determine the
same original visit, even if several ideal corners share a phase. -/
theorem finiteOppositeVisitAt_inj_on_indices {t : FiniteTree} {i j : ℕ}
    (hi : i < (finiteContourOppositeVisits t).length) (hj : j < (finiteContourOppositeVisits t).length)
    (h : finiteOppositeVisitAt t i = finiteOppositeVisitAt t j) : i = j := by
  apply (finiteContourOppositeVisits_nodup t).eq_of_getElem_eq hi hj
  simpa only [finiteOppositeVisitAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] using h

/-- The phase at each index is the jointly Borel start marker of that
actual directed visit. At the closing index it is the old-root phase. -/
def finiteOriginIndexedVisitPhase (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (i : ℕ) : ℝ :=
  f t (contourVisitStartTag (decode t.val.1 t.val.2) (finiteOppositeVisitAt t.val i))

theorem measurable_finiteOriginIndexedVisitPhase {f : StrictFiniteTree 0 → ContourCornerTag → ℝ}
    (hf : Measurable (fun q : StrictFiniteTree 0 × ContourCornerTag => f q.1 q.2))
    (i : ℕ) : Measurable (fun t => finiteOriginIndexedVisitPhase f t i) :=
  hf.comp (measurable_id.prodMk ((measurable_finiteOppositeVisitStartTag i).comp measurable_subtype_coe))

theorem finiteOriginIndexedVisitPhase_initial (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) : finiteOriginIndexedVisitPhase f t 0 = f t none := by
  have h : (finiteContourOppositeVisits t.val)[0]? = some ([],true) := by
    rw [←List.head?_eq_getElem?]
    exact (contourOppositeVisits_head_last _).1
  simp [finiteOriginIndexedVisitPhase,finiteOppositeVisitAt,h,contourVisitStartTag,
    contourCornerTag,tagParent]

theorem finiteOriginIndexedVisitPhase_closing (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) :
    finiteOriginIndexedVisitPhase f t (finiteContourOppositeVisits t.val).length = f t none := by
  simp [finiteOriginIndexedVisitPhase,finiteOppositeVisitAt,contourVisitStartTag,
    contourCornerTag,tagParent]

/-- The next indexed phase is the actual end tag of the current visit,
including the physical return to the implicit old root. -/
theorem finiteOriginIndexedVisitPhase_next (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) {i : ℕ} (hi : i < (finiteContourOppositeVisits t.val).length) :
    finiteOriginIndexedVisitPhase f t (i+1) =
      f t (contourVisitEndTag (decode t.val.1 t.val.2) (finiteOppositeVisitAt t.val i)) := by
  let T := decode t.val.1 t.val.2
  let L := finiteContourOppositeVisits t.val
  change i < L.length at hi
  by_cases hj : i+1 < L.length
  · have h := (List.isChain_iff_getElem.mp (contourOppositeVisits_corner_chain T)) i hj
    change contourVisitEndTag T L[i] = contourVisitStartTag T L[i+1] at h
    change f t (contourVisitStartTag T (L[i+1]?.getD ([],true))) =
      f t (contourVisitEndTag T (L[i]?.getD ([],true)))
    rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hi,Option.getD_some,Option.getD_some,h]
  · have hj' : i+1 = L.length := by omega
    have hl : L[i]? = some ([],false) := by
      have he : i = L.length-1 := by omega
      rw [he,←List.getLast?_eq_getElem?]
      exact (contourOppositeVisits_head_last T).2
    rw [hj',finiteOriginIndexedVisitPhase_closing]
    simp [finiteOppositeVisitAt,show (finiteContourOppositeVisits t.val)[i]? = some ([],false) from hl,
      contourVisitEndTag,contourCornerTag,tagParent]

/-- The indexed geometric clock uses the literal original corner phases.
For the two-leaf surface the interval coordinate suffices. -/
def finiteOriginIndexedContourAbscissa (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (u : I) : ℝ :=
  if 2 ≤ t.val.1.numLeaves then
    interpolateContourAbscissas (liftContourAbscissas (finiteOriginIndexedVisitPhase f t))
      (((finiteContourOppositeVisits t.val).length:ℝ)*(u:ℝ))
  else u

theorem finiteOriginIndexedContourAbscissa_strictMono (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) : StrictMono (finiteOriginIndexedContourAbscissa f t) := by
  intro s u hSU
  have h : (s:ℝ) < (u:ℝ) := hSU
  by_cases hN : 2 ≤ t.val.1.numLeaves
  · simp only [finiteOriginIndexedContourAbscissa,hN,ite_true]
    have hD : (0:ℝ) < (finiteContourOppositeVisits t.val).length :=
      Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
    apply strictMonoOn_interpolateContourAbscissas _ (strictMono_liftContourAbscissas _)
    · exact mul_nonneg hD.le s.2.1
    · exact mul_nonneg hD.le u.2.1
    · exact mul_lt_mul_of_pos_left h hD
  · simpa only [finiteOriginIndexedContourAbscissa,hN,ite_false] using h

theorem measurable_finiteOriginIndexedContourAbscissa
    {f : StrictFiniteTree 0 → ContourCornerTag → ℝ}
    (hf : Measurable (fun q : StrictFiniteTree 0 × ContourCornerTag => f q.1 q.2))
    (u : I) : Measurable (fun t => finiteOriginIndexedContourAbscissa f t u) := by
  have hSize : Measurable (fun t : StrictFiniteTree 0 => t.val.1.numLeaves) := by
    have h : Measurable (fun t : FiniteTree => t.1.numLeaves) :=
      WP.V5.BC.measurable_sigma_sections _ (fun s => by
        change Measurable (fun _ : Coordinates s => s.numLeaves)
        exact measurable_const)
    exact h.comp measurable_subtype_coe
  have hD : Measurable (fun t : StrictFiniteTree 0 => ((finiteContourOppositeVisits t.val).length:ℝ)) := by
    simp only [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
    exact (measurable_of_countable (fun n : ℕ => ((4*n-2:ℕ):ℝ))).comp hSize
  unfold finiteOriginIndexedContourAbscissa
  exact Measurable.ite (measurableSet_le measurable_const hSize)
    (measurable_interpolateContourAbscissas _ (fun i =>
      measurable_liftContourAbscissas _ (measurable_finiteOriginIndexedVisitPhase hf) i)
      _ (hD.mul measurable_const)) measurable_const

end WP.V5.Brownian.BC
