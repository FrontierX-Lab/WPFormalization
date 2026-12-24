import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitTimes
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereLeafTimeKernel

/-! Opposite traversal of exactly the same finite physical edges and
marked leaf horocycles. The original contour API is kept. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FirstCut HeadBlob CyclicReroot

private def reverseVisitDirection (v : List Bool × Bool) : List Bool × Bool :=
  (v.1,!v.2)

/-- Follow the right child first in the original tree. The Boolean
addresses and edge labels retain their meanings in the realized atlas. -/
def contourOppositeVisits : AngleTree → List (List Bool × Bool)
  | .nil => [([],true),([],false)]
  | .node _ L R =>
      [([],true)] ++ (contourOppositeVisits R).map (fun q => (true :: q.1,q.2)) ++
        (contourOppositeVisits L).map (fun q => (false :: q.1,q.2)) ++ [([],false)]

/-- The clockwise order reverses visits and reverses the direction along
each same physical edge. Its addresses do not change. -/
theorem contourOppositeVisits_eq_reverse (T : AngleTree) :
    contourOppositeVisits T = (contourEdgeVisits T).reverse.map reverseVisitDirection := by
  induction T with
  | nil => rfl
  | node ab L R ihL ihR =>
    simp [contourOppositeVisits,contourEdgeVisits,ihL,ihR,List.reverse_append,
      ←List.map_reverse,List.map_map,List.append_assoc,Function.comp_def,reverseVisitDirection]

def finiteContourOppositeVisits (t : FiniteTree) : List (List Bool × Bool) :=
  contourOppositeVisits (decode t.1 t.2)

theorem finiteContourOppositeVisits_length (t : FiniteTree) :
    (finiteContourOppositeVisits t).length = (finiteContourEdgeVisits t).length := by
  simp only [finiteContourOppositeVisits,finiteContourEdgeVisits,contourOppositeVisits_eq_reverse,
    List.length_map,List.length_reverse]

/-- Opposite traversal preserves the same original edge address at the
reflected visit index and reverses the direction of motion on it. -/
theorem finiteContourOppositeVisits_get (t : FiniteTree)
    (i : Fin (finiteContourEdgeVisits t).length) :
    (finiteContourOppositeVisits t).get (i.rev.cast (finiteContourOppositeVisits_length t).symm) =
      (((finiteContourEdgeVisits t).get i).1,!((finiteContourEdgeVisits t).get i).2) := by
  have hEq : finiteContourOppositeVisits t =
      (finiteContourEdgeVisits t).reverse.map reverseVisitDirection :=
    contourOppositeVisits_eq_reverse _
  have hi : (finiteContourEdgeVisits t).length-1-i.rev.val = i.val := by
    have h := i.isLt
    simp only [Fin.val_rev]
    omega
  simp only [List.get_eq_getElem,List.getElem_map,List.getElem_reverse,hEq,Fin.val_cast,
    hi,reverseVisitDirection]

/-- The identical address also retains its original finite label. -/
theorem finiteContourOppositeVisits_preserve_actual_label (t : FiniteTree)
    (i : Fin (finiteContourEdgeVisits t).length) :
    ((trace (.inl t) ((finiteContourOppositeVisits t).get
      (i.rev.cast (finiteContourOppositeVisits_length t).symm)).1).map Prod.snd) =
      (trace (.inl t) ((finiteContourEdgeVisits t).get i).1).map Prod.snd := by
  rw [finiteContourOppositeVisits_get]

def finiteContourOppositeEdgeFullyVisited (t : FiniteTree) (e : Edge (.inl t)) (s u : I) : Prop :=
  ∀ i : Fin (finiteContourOppositeVisits t).length, ((finiteContourOppositeVisits t).get i).1 = e.val →
    (s:ℝ) ≤ i.val / ((finiteContourOppositeVisits t).length:ℝ) ∧
      ((i.val:ℝ)+1)/((finiteContourOppositeVisits t).length:ℝ) ≤ u

/-- The same actual edges are fully visited in reflected time intervals. -/
theorem finiteContourOppositeEdgeFullyVisited_iff (t : FiniteTree) (e : Edge (.inl t)) (s u : I) :
    finiteContourOppositeEdgeFullyVisited t e s u ↔
      finiteContourEdgeFullyVisited t e (unitInterval.symm u) (unitInterval.symm s) := by
  let D := (finiteContourEdgeVisits t).length
  have hD : 0 < D := by
    dsimp only [D]
    rw [finiteContourEdgeVisits_length]
    have := t.1.numLeaves_pos
    omega
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hIdx (i : Fin D) :
      (((i.rev.cast (finiteContourOppositeVisits_length t).symm).val : ℕ):ℝ) =
        (D:ℝ)-(i.val:ℝ)-1 := by
    simp only [Fin.val_cast,Fin.val_rev]
    have hi := i.isLt
    change ((D-(i.val+1):ℕ):ℝ) = _
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    ring
  have hBounds (i : Fin D) :
      ((s:ℝ) ≤ (i.rev.cast (finiteContourOppositeVisits_length t).symm).val /
          ((finiteContourOppositeVisits t).length:ℝ) ∧
        (((i.rev.cast (finiteContourOppositeVisits_length t).symm).val:ℝ)+1) /
          ((finiteContourOppositeVisits t).length:ℝ) ≤ u) ↔
      ((unitInterval.symm u: I):ℝ) ≤ i.val/(D:ℝ) ∧
        ((i.val:ℝ)+1)/(D:ℝ) ≤ unitInterval.symm s := by
    rw [hIdx,finiteContourOppositeVisits_length]
    change ((s:ℝ) ≤ ((D:ℝ)-(i.val:ℝ)-1)/(D:ℝ) ∧
        ((D:ℝ)-(i.val:ℝ)-1+1)/(D:ℝ) ≤ (u:ℝ)) ↔
      (1-(u:ℝ) ≤ (i.val:ℝ)/(D:ℝ) ∧ ((i.val:ℝ)+1)/(D:ℝ) ≤ 1-(s:ℝ))
    rw [le_div_iff₀ hD',div_le_iff₀ hD',le_div_iff₀ hD',div_le_iff₀ hD']
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  constructor
  · intro h i hi
    exact (hBounds i).mp (h (i.rev.cast (finiteContourOppositeVisits_length t).symm)
      (by rwa [finiteContourOppositeVisits_get]))
  · intro h i hi
    let j := (i.cast (finiteContourOppositeVisits_length t)).rev
    have hj : j.rev.cast (finiteContourOppositeVisits_length t).symm = i := by
      apply Fin.ext
      simp [j,Fin.rev_rev]
    have hJ : ((finiteContourEdgeVisits t).get j).1 = e.val := by
      rwa [←hj,finiteContourOppositeVisits_get] at hi
    have hB := (hBounds j).mpr (h j hJ)
    rwa [hj] at hB

/-- Reverse the normalized clock on the original interval. Both original
endpoint times and all intervening times use the continuous same path. -/
def reverseContourClock (f : C(I,ℝ)) : C(I,ℝ) :=
  f.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩

theorem reverseContourClock_isometry : Isometry reverseContourClock := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro t
    exact ContinuousMap.dist_apply_le_dist (unitInterval.symm t)
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro t
    have h := ContinuousMap.dist_apply_le_dist (f:=reverseContourClock f) (g:=reverseContourClock g)
      (unitInterval.symm t)
    simpa [reverseContourClock,unitInterval.symm_symm] using h

/-- The same coupled original normalized heights converge under time
reversal on both sides, with no new law-identification premise. -/
theorem tendsto_original_normalized_height_reverse {X : Type*} {l : Filter X}
    (tree : X → FiniteTree) (limit : C(I,ℝ))
    (h : Tendsto (fun x => finiteNormalizedContourHeight (tree x)) l (𝓝 limit)) :
    Tendsto (fun x => reverseContourClock (finiteNormalizedContourHeight (tree x)))
      l (𝓝 (reverseContourClock limit)) :=
  reverseContourClock_isometry.continuous.continuousAt.tendsto.comp h

/-- Exact opposite visit time of each same original labelled leaf,
including the old root leaf now at the other clock endpoint. -/
def actualOppositeContourLeafTimes (n : ℕ) (t : StrictFiniteTree 0) (i : Fin (n+1)) : I :=
  unitInterval.symm (finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i))

theorem measurable_actualOppositeContourLeafTimes (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun t => actualOppositeContourLeafTimes n t i) :=
  unitInterval.continuous_symm.measurable.comp
    (measurable_finiteContourLeafVisitTime.comp
      (measurable_id.prodMk (measurable_finitePhysicalLeafAddressAt i)))

/-- The clock reversal reads the same labelled non-root leaf at the end
of the exact opposite entering traversal of its original edge. -/
theorem actualOppositeContourLeafTimes_at_entry_end (n : ℕ) (t : StrictFiniteTree 0)
    (i : Fin (n+1)) (p : List Bool) (hp : finitePhysicalLeafAddressAt t i = some p) :
    ∃ j : Fin (finiteContourOppositeVisits t.val).length,
      (finiteContourOppositeVisits t.val).get j = (p,true) ∧
        (actualOppositeContourLeafTimes n t i:ℝ) =
          ((j.val:ℝ)+1)/(finiteContourOppositeVisits t.val).length := by
  obtain ⟨v,_,hv⟩ := finitePhysicalLeafAddressAt_leaf t i
  have hV : ValidAddress (.inl t.val) p := by
    have he := v.property
    rw [hv,hp] at he
    exact he
  obtain ⟨k,hk,hTime⟩ := finiteContourLeafVisitTime_at_return_visit t.val p hV
  let E := finiteContourEdgeVisits t.val
  let j := k.rev.cast (finiteContourOppositeVisits_length t.val).symm
  have hLen : (finiteContourOppositeVisits t.val).length = E.length :=
    finiteContourOppositeVisits_length t.val
  have hkLen : k.val+1 ≤ E.length := Nat.succ_le_of_lt k.isLt
  have hPos : 0 < (E.length:ℝ) := Nat.cast_pos.mpr (by omega)
  have hj : (j.val:ℝ) = (E.length:ℝ)-(k.val:ℝ)-1 := by
    simp only [j,Fin.val_cast,Fin.val_rev]
    change ((E.length-(k.val+1):ℕ):ℝ) = _
    rw [Nat.cast_sub hkLen,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨j,?_,?_⟩
  · rw [show j = k.rev.cast (finiteContourOppositeVisits_length t.val).symm from rfl,
      finiteContourOppositeVisits_get,hk]
    rfl
  · unfold actualOppositeContourLeafTimes
    rw [hp]
    change 1-(finiteContourLeafVisitTime t.val (some p):ℝ) = _
    rw [hTime,hj,hLen]
    change 1-(k.val:ℝ)/(E.length:ℝ) =
      ((E.length:ℝ)-(k.val:ℝ)-1+1)/(E.length:ℝ)
    field_simp [hPos.ne']
    ring

/-- The degenerate root occurrence is the same labelled root at the
opposite endpoint of the reversed unit clock. -/
theorem actualOppositeContourLeafTimes_old_root (n : ℕ) (t : StrictFiniteTree 0) :
    actualOppositeContourLeafTimes n t 0 = 1 := by
  have hZero : finitePhysicalLeafAddressAt t 0 = none := by
    simp [finitePhysicalLeafAddressAt,finitePhysicalLeafAddresses]
  simp [actualOppositeContourLeafTimes,hZero,finiteContourLeafVisitTime]

private theorem contourClock_symm_distance_eq (s u : I) :
    |((unitInterval.symm s:I):ℝ)-((unitInterval.symm u:I):ℝ)| = |(s:ℝ)-(u:ℝ)| := by
  change |1-(s:ℝ)-(1-(u:ℝ))| = _
  rw [show 1-(s:ℝ)-(1-(u:ℝ)) = -((s:ℝ)-(u:ℝ)) by ring,abs_neg]

/-- Reversing both clocks preserves the exact nearest leaf index,
including the same original tie choice. -/
theorem nearestLeafIndex_opposite_clock {n : ℕ} (times : Fin (n+1) → I) (s : I) :
    nearestLeafIndex (fun i => unitInterval.symm (times i)) (unitInterval.symm s) = nearestLeafIndex times s := by
  classical
  unfold nearestLeafIndex
  congr 1
  change Finset.univ.filter (fun i : Fin (n+1) => ∀ j : Fin (n+1),
    |((unitInterval.symm s:I):ℝ)-unitInterval.symm (times i)| ≤
      |((unitInterval.symm s:I):ℝ)-unitInterval.symm (times j)|) =
    Finset.univ.filter (fun i : Fin (n+1) => ∀ j : Fin (n+1), |(s:ℝ)-times i| ≤ |(s:ℝ)-times j|)
  simp only [contourClock_symm_distance_eq]

end WP.V5.Brownian.BC
