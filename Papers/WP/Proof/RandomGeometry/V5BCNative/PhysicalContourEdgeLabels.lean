import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyLeafGrid

/-! The actual label of the currently visited physical edge in the
opposite contour, with the incoming-edge convention at vertices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped unitInterval
open Set MeasureTheory

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling CodeCoordinates

/-- The exact edge label at an index in the physical opposite contour. -/
def actualOppositeContourEdgeLabel (t : StrictFiniteTree 0) (k : ℕ) : ℝ :=
  ((trace (.inl t.val) (finiteOppositeVisitAt t.val k).1).map Prod.snd).getD 0

/-- At a vertex take the preceding edge's label. At time zero take the
initial root edge's label. These are the original adjacent-edge choices. -/
def actualOppositeContourLabelValue (t : StrictFiniteTree 0) (u : I) : ℝ :=
  let D := ((finiteContourOppositeVisits t.val).length:ℝ)
  actualOppositeContourEdgeLabel t (⌈D*(u:ℝ)⌉₊-1)

/-- Read the exact signed label on the native child of the same red visit. -/
theorem FiniteOriginIndexedRedVisit.child_label_eq_edge_label
    {t : StrictFiniteTree 0} {R : FiniteRealization t.val} {k : ℕ} {l u : ℝ}
    (row : FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val k) l u) :
    incomingLabel (.inl t.val) row.child = actualOppositeContourEdgeLabel t k := by
  simp only [incomingLabel,row.child_eq,Option.bind_some,actualOppositeContourEdgeLabel]

/-- The midpoint time of a complete unit-speed original visit. -/
def actualOppositeContourVisitMidpoint (t : StrictFiniteTree 0)
    (k : Fin (finiteContourOppositeVisits t.val).length) : I :=
  ⟨((k.val:ℝ)+1/2)/(finiteContourOppositeVisits t.val).length, by
    have hD : 0 < ((finiteContourOppositeVisits t.val).length:ℝ) :=
      Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
    have hk : (k.val:ℝ)+1 ≤ ((finiteContourOppositeVisits t.val).length:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    refine ⟨div_nonneg (by positivity) hD.le,(div_le_one hD).mpr ?_⟩
    linarith only [hk]⟩

theorem actualOppositeContourLabelValue_at_midpoint (t : StrictFiniteTree 0)
    (k : Fin (finiteContourOppositeVisits t.val).length) :
    actualOppositeContourLabelValue t (actualOppositeContourVisitMidpoint t k) =
      actualOppositeContourEdgeLabel t k.val := by
  let D := ((finiteContourOppositeVisits t.val).length:ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  have hTime : D*((actualOppositeContourVisitMidpoint t k:ℝ)) = (k.val:ℝ)+1/2 := by
    change D*(((k.val:ℝ)+1/2)/D) = _
    exact mul_div_cancel₀ _ hD.ne' |>.trans (by ring)
  have hUp : ⌈(k.val:ℝ)+1/2⌉₊ ≤ k.val+1 := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith
  have hLow : k.val < ⌈(k.val:ℝ)+1/2⌉₊ := Nat.cast_lt.mp
    ((show (k.val:ℝ) < (k.val:ℝ)+1/2 by linarith).trans_le (Nat.le_ceil _))
  change actualOppositeContourEdgeLabel t (⌈D*((actualOppositeContourVisitMidpoint t k:ℝ))⌉₊-1) = _
  rw [hTime,show ⌈(k.val:ℝ)+1/2⌉₊-1 = k.val by omega]

/-- At each true leaf-grid time the physical step signal is the exact
signed label of that same ordinary leaf, including the incoming root. -/
theorem actualOppositeContourLabelValue_at_leaf (t : StrictFiniteTree 0)
    (i : Fin (t.val.1.numLeaves+1)) :
    actualOppositeContourLabelValue t (actualOppositeContourLeafTimes t.val.1.numLeaves t i) =
      actualFiniteContourLeafLabel t i := by
  let D := (finiteContourOppositeVisits t.val).length
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  let N := t.val.1.numLeaves
  cases hA : finitePhysicalLeafAddressAt t i with
  | none =>
      have hOne : actualOppositeContourLeafTimes N t i = 1 := by
        simp [actualOppositeContourLeafTimes,hA,finiteContourLeafVisitTime]
      have hLast : (finiteContourOppositeVisits t.val)[D-1]? = some ([],false) := by
        change (finiteContourOppositeVisits t.val)[(finiteContourOppositeVisits t.val).length-1]? = _
        rw [←List.getLast?_eq_getElem?]
        exact (contourOppositeVisits_head_last _).2
      change actualOppositeContourEdgeLabel t (⌈(D:ℝ)*(actualOppositeContourLeafTimes N t i:ℝ)⌉₊-1) = _
      rw [hOne,show ((1:I):ℝ) = 1 from rfl,mul_one,Nat.ceil_natCast]
      simp [actualOppositeContourEdgeLabel,finiteOppositeVisitAt,hLast,actualFiniteContourLeafLabel,hA,trace]
  | some p =>
      obtain ⟨j,hVisit,hTime⟩ := actualOppositeContourLeafTimes_at_entry_end N t i p hA
      have hT : (D:ℝ)*(actualOppositeContourLeafTimes N t i:ℝ) = ((j.val+1:ℕ):ℝ) := by
        rw [hTime,Nat.cast_add,Nat.cast_one]
        change (D:ℝ)*(((j.val:ℝ)+1)/(D:ℝ)) = _
        rw [mul_comm,div_mul_cancel₀ _ hD.ne']
      have hVisit' : (finiteContourOppositeVisits t.val)[j.val]? = some (p,true) := by
        simpa only [List.getElem?_eq_getElem j.isLt,List.get_eq_getElem] using congrArg some hVisit
      change actualOppositeContourEdgeLabel t (⌈(D:ℝ)*(actualOppositeContourLeafTimes N t i:ℝ)⌉₊-1) = _
      rw [hT,Nat.ceil_natCast,add_tsub_cancel_right]
      simp only [actualOppositeContourEdgeLabel,finiteOppositeVisitAt,hVisit',Option.getD_some,
        actualFiniteContourLeafLabel,hA,Option.bind_some]

private theorem measurable_of_countable_right {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [Countable B] [MeasurableSingletonClass B]
    (f : A × B → C) (hf : ∀ b, Measurable (fun a => f (a,b))) : Measurable f := by
  intro U hU
  have he : f ⁻¹' U = ⋃ b : B,
      (fun a : A×B => f (a.1,b)) ⁻¹' U ∩ Prod.snd ⁻¹' {b} := by
    ext a
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro ha
      exact ⟨a.2,by simpa only [Prod.mk.eta] using ha,rfl⟩
    · rintro ⟨b,hb,he⟩
      subst b
      simpa only [Prod.mk.eta] using hb
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    ((hf b).comp measurable_fst hU).inter (measurable_snd (measurableSet_singleton b))

/-- Reading any fixed physical edge index from the same raw tree is Borel. -/
theorem measurable_actualOppositeContourEdgeLabel (k : ℕ) :
    Measurable (fun t : StrictFiniteTree 0 => actualOppositeContourEdgeLabel t k) := by
  let eval (p : Code×List Bool) := ((trace p.1 p.2).map Prod.snd).getD 0
  have hEval : Measurable eval := measurable_of_countable_right _ measurable_trace_label
  have hQ := (measurable_finiteOppositeVisitAt k).comp (measurable_subtype_coe :
    Measurable (Subtype.val : StrictFiniteTree 0 → FiniteTree))
  exact hEval.comp ((measurable_inl.comp measurable_subtype_coe).prodMk hQ.fst)

/-- The physical step label is jointly Borel in the actual finite tree
and its physical contour coordinate, including the vertex convention. -/
theorem measurable_actualOppositeContourLabelValue :
    Measurable (fun q : StrictFiniteTree 0×I => actualOppositeContourLabelValue q.1 q.2) := by
  have hEdge : Measurable (fun q : StrictFiniteTree 0×ℕ => actualOppositeContourEdgeLabel q.1 q.2) :=
    measurable_of_countable_right _ measurable_actualOppositeContourEdgeLabel
  have hD : Measurable (fun t : FiniteTree => ((finiteContourOppositeVisits t).length:ℝ)) := by
    simp only [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
    apply WP.V5.BC.measurable_sigma_sections
    intro s
    change Measurable (fun _ : Coordinates s => ((4*s.numLeaves-2:ℕ):ℝ))
    exact measurable_const
  have hDuration : Measurable (fun q : StrictFiniteTree 0×I => ((finiteContourOppositeVisits q.1.val).length:ℝ)) :=
    hD.comp (measurable_subtype_coe.comp measurable_fst)
  have hk : Measurable (fun q : StrictFiniteTree 0×I =>
      ⌈((finiteContourOppositeVisits q.1.val).length:ℝ)*(q.2:ℝ)⌉₊-1) :=
    (measurable_of_countable (fun k : ℕ => k-1)).comp
      (Nat.measurable_ceil.comp (hDuration.mul (measurable_subtype_coe.comp measurable_snd)))
  exact hEdge.comp (measurable_fst.prodMk hk)

/-- Read the same physical edge labels in the paper's ordinary traversal.
At a turn the next adjacent edge fixes the corner convention. -/
def actualOrdinaryContourLabelValue (t : StrictFiniteTree 0) (u : I) : ℝ :=
  actualOppositeContourLabelValue t (unitInterval.symm u)

theorem measurable_actualOrdinaryContourLabelValue :
    Measurable (fun q : StrictFiniteTree 0×I => actualOrdinaryContourLabelValue q.1 q.2) :=
  measurable_actualOppositeContourLabelValue.comp
    (measurable_fst.prodMk (unitInterval.measurable_symm.comp measurable_snd))

/-- Exact midpoint under the original left-first traversal. -/
def actualOrdinaryContourVisitMidpoint (t : StrictFiniteTree 0)
    (k : Fin (finiteContourEdgeVisits t.val).length) : I :=
  unitInterval.symm (actualOppositeContourVisitMidpoint t
    (k.rev.cast (finiteContourOppositeVisits_length t.val).symm))

theorem actualOrdinaryContourVisitMidpoint_val (t : StrictFiniteTree 0)
    (k : Fin (finiteContourEdgeVisits t.val).length) :
    (actualOrdinaryContourVisitMidpoint t k:ℝ) =
      ((k.val:ℝ)+1/2)/(finiteContourEdgeVisits t.val).length := by
  let D := (finiteContourEdgeVisits t.val).length
  let j := k.rev.cast (finiteContourOppositeVisits_length t.val).symm
  have hDj : (finiteContourOppositeVisits t.val).length = D := finiteContourOppositeVisits_length t.val
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (hDj ▸ finiteContourOppositeVisits_length_pos t.val)
  have hj : (j.val:ℝ) = (D:ℝ)-(k.val:ℝ)-1 := by
    have hk : k.val+1 ≤ D := Nat.succ_le_of_lt k.isLt
    change ((D-(k.val+1):ℕ):ℝ) = _
    rw [Nat.cast_sub hk,Nat.cast_add,Nat.cast_one]
    ring
  change 1-((j.val:ℝ)+1/2)/(finiteContourOppositeVisits t.val).length = ((k.val:ℝ)+1/2)/(D:ℝ)
  rw [hj,congrArg (fun n : ℕ => (n:ℝ)) hDj]
  field_simp [hD.ne']
  ring

/-- Reflection retains the exact original address and its signed label
at every ordinary midpoint. -/
theorem actualOrdinaryContourLabelValue_at_midpoint (t : StrictFiniteTree 0)
    (k : Fin (finiteContourEdgeVisits t.val).length) :
    actualOrdinaryContourLabelValue t (actualOrdinaryContourVisitMidpoint t k) =
      ((trace (.inl t.val) ((finiteContourEdgeVisits t.val).get k).1).map Prod.snd).getD 0 := by
  let j := k.rev.cast (finiteContourOppositeVisits_length t.val).symm
  change actualOppositeContourLabelValue t (unitInterval.symm
    (unitInterval.symm (actualOppositeContourVisitMidpoint t j))) = _
  rw [unitInterval.symm_symm,actualOppositeContourLabelValue_at_midpoint]
  have hQ := finiteContourOppositeVisits_get t.val k
  change (finiteContourOppositeVisits t.val).get j = _ at hQ
  unfold actualOppositeContourEdgeLabel finiteOppositeVisitAt
  rw [List.getElem?_eq_getElem j.isLt,Option.getD_some,←List.get_eq_getElem,hQ]

end WP.V5.Brownian.BC
