import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualContourLocalLabelBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitEndpoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.FiniteTrace

/-! Consecutive original signed edge labels move by at most two true
log-sine increments, including the left-to-right corner turn. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common HeadBlob CyclicReroot VertexRoot WP.V5.Brownian.BC.Geometry

private def originalVisitLabelsAtBase : AngleTree → ℝ → List ℝ
  | .nil, x => [x,x]
  | .node ab L R, x =>
    [x] ++ originalVisitLabelsAtBase L (x + leftLabelIncrement ab.1 ab.2) ++
      originalVisitLabelsAtBase R (x + rightLabelIncrement ab.1 ab.2) ++ [x]

private theorem originalVisitLabelsAtBase_head_last (T : AngleTree) (x : ℝ) :
    (originalVisitLabelsAtBase T x).head? = some x ∧
      (originalVisitLabelsAtBase T x).getLast? = some x := by
  cases T with
  | nil => exact ⟨rfl,rfl⟩
  | node ab L R =>
    refine ⟨rfl,?_⟩
    change (([x] ++ originalVisitLabelsAtBase L (x + leftLabelIncrement ab.1 ab.2) ++
      originalVisitLabelsAtBase R (x + rightLabelIncrement ab.1 ab.2)) ++ [x]).getLast? = some x
    rw [List.getLast?_append]
    rfl

private theorem originalVisitLabelsAtBase_traceFrom (c : Code) (T : AngleTree) (x : ℝ) :
    originalVisitLabelsAtBase T x = (contourEdgeVisits T).map (fun q =>
      ((traceFrom c (.finite T,x) q.1).map Prod.snd).getD 0) := by
  induction T generalizing x with
  | nil => rfl
  | node ab L R hl hr =>
    simp only [originalVisitLabelsAtBase,contourEdgeVisits,List.map_append,List.map_cons,
      List.map_nil,List.map_map]
    rw [hl,hr]
    rfl

private def allOriginalLabelMovesBounded (K : ℝ) : AngleTree → Prop
  | .nil => True
  | .node ab L R => |leftLabelIncrement ab.1 ab.2| ≤ K ∧ |rightLabelIncrement ab.1 ab.2| ≤ K ∧
    allOriginalLabelMovesBounded K L ∧ allOriginalLabelMovesBounded K R

private theorem allOriginalLabelMovesBounded_decode (K : ℝ) (s : Shape) (x : Coordinates s)
    (h : ∀ j : CubicIndex s,
      let ab := cubicAngles s x j
      |leftLabelIncrement ab.1 ab.2| ≤ K ∧ |rightLabelIncrement ab.1 ab.2| ≤ K) :
    allOriginalLabelMovesBounded K (decode s x) := by
  induction s with
  | nil => trivial
  | node u L R hl hr =>
    cases u
    exact ⟨(h (.inl ())).1,(h (.inl ())).2,
      hl _ (fun j => h (.inr (.inl j))), hr _ (fun j => h (.inr (.inr j)))⟩

private theorem originalVisitLabelsAtBase_isChain (K : ℝ) (hK : 0 ≤ K) (T : AngleTree)
    (h : allOriginalLabelMovesBounded K T) (x : ℝ) :
    (originalVisitLabelsAtBase T x).IsChain (fun x y => |x - y| ≤ 2 * K) := by
  induction T generalizing x with
  | nil => simp [originalVisitLabelsAtBase,show 0 ≤ 2 * K by positivity]
  | node ab L R hl hr =>
    obtain ⟨hL,hR,hTL,hTR⟩ := h
    let a := leftLabelIncrement ab.1 ab.2
    let b := rightLabelIncrement ab.1 ab.2
    have hA : |a| ≤ K := hL
    have hB : |b| ≤ K := hR
    let X := originalVisitLabelsAtBase L (x + a)
    let Y := originalVisitLabelsAtBase R (x + b)
    change ([x] ++ X ++ Y ++ [x]).IsChain _
    have hX : X.IsChain (fun z w => |z - w| ≤ 2 * K) := hl hTL (x + a)
    have hY : Y.IsChain (fun z w => |z - w| ≤ 2 * K) := hr hTR (x + b)
    obtain ⟨hXn,hXx⟩ := originalVisitLabelsAtBase_head_last L (x + a)
    obtain ⟨hYn,hYx⟩ := originalVisitLabelsAtBase_head_last R (x + b)
    change X.head? = _ at hXn
    change X.getLast? = _ at hXx
    change Y.head? = _ at hYn
    change Y.getLast? = _ at hYx
    have hInit : ([x] ++ X).IsChain (fun z w : ℝ => |z - w| ≤ 2 * K) := by
      apply (List.IsChain.singleton _).append hX
      simp only [List.getLast?_singleton,hXn,Option.mem_def,Option.some.injEq]
      rintro _ rfl _ rfl
      rw [show x - (x + a) = -a by ring,abs_neg]
      exact hA.trans (by linarith)
    have hMid := hInit.append hY
    refine (hMid ?_).append (List.IsChain.singleton _) ?_
    · simp only [List.getLast?_append,hXx,hYn,Option.some_or,Option.mem_def,Option.some.injEq]
      rintro _ rfl _ rfl
      rw [show x + a-(x + b) = a - b by ring]
      have h := abs_sub_le a 0 b
      rw [sub_zero,zero_sub,abs_neg] at h
      exact h.trans (by linarith)
    · simp only [List.getLast?_append,hYx,List.head?_singleton,Option.some_or,Option.mem_def,
        Option.some.injEq]
      rintro _ rfl _ rfl
      rw [show x + b - x = b by ring]
      exact hB.trans (by linarith)

/-- Literal ordinary physical visit edge labels in their exact DFS order. -/
def finiteContourSignedVisitLabels (t : FiniteTree) : List ℝ :=
  (finiteContourEdgeVisits t).map (fun q => ((trace (.inl t) q.1).map Prod.snd).getD 0)

/-- Consecutive edge labels of the true finite contour change by at most
four times the logarithmic bound as soon as every cubic angle passes the cutoff. -/
theorem actual_contour_consecutive_signed_labels_le_log (ε : ℝ) (hε : 0 < ε) (t : FiniteTree)
    (hCutoff : ε ≤ Real.pi / 2) (ht : t ∉ originalContourSmallAngleEvent ε) :
    (finiteContourSignedVisitLabels t).IsChain
      (fun x y => |x - y| ≤ 2 * (2 * Real.log (Real.pi / (2 * ε)))) := by
  let K := 2 * Real.log (Real.pi / (2 * ε))
  have hK : 0 ≤ K := by
    dsimp only [K]
    apply mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr ?_))
    linarith
  have hMoves := allOriginalLabelMovesBounded_decode K t.1 t.2
    (actual_cubic_label_increments_le_log ε hε t ht)
  have h := originalVisitLabelsAtBase_isChain K hK (decode t.1 t.2) hMoves 0
  rw [originalVisitLabelsAtBase_traceFrom (Sum.inl t)] at h
  exact h

end WP.V5.Brownian.BC
