import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourWindowVertices
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor

/-! The unit-speed combinatorial height of the original DFS. Every
edge contributes exactly the fraction of its length currently beneath the
walking point. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology BigOperators

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

private def contourRamp (i : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (x-(i:ℝ)))

private theorem contourRamp_zero {i : ℕ} {x : ℝ} (h : x ≤ (i:ℝ)) :
    contourRamp i x = 0 := by
  rw [contourRamp,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

private theorem contourRamp_one {i : ℕ} {x : ℝ} (h : (i:ℝ)+1 ≤ x) :
    contourRamp i x = 1 := by
  unfold contourRamp
  exact min_eq_left ((le_sub_iff_add_le.mpr (by simpa only [add_comm] using h)).trans (le_max_right _ _))

private theorem contourRamp_step (i : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    contourRamp i ((i:ℝ)+θ) = θ := by
  unfold contourRamp
  rw [show (i:ℝ)+θ-(i:ℝ)=θ by ring,max_eq_right hθ.1,min_eq_right hθ.2]

private def contourEdgeHeight (T : AngleTree) (p : List Bool) (x : ℝ) : ℝ :=
  contourRamp ((contourEdgeVisits T).idxOf (p,true)) x -
    contourRamp ((contourEdgeVisits T).idxOf (p,false)) x

/-- The unit-speed contour height starts at the implicit root leaf.
Its ramp representation uses only the original paired visit indices. -/
def contourHeightAt (T : AngleTree) (x : ℝ) : ℝ :=
  ∑ p ∈ contourAddresses T, contourEdgeHeight T p x

theorem continuous_contourHeightAt (T : AngleTree) :
    Continuous (contourHeightAt T) := by
  unfold contourHeightAt
  apply continuous_finsetSum
  intro p hp
  unfold contourEdgeHeight contourRamp
  fun_prop

private theorem contourVisitIdx_getElem? {T : AngleTree} {p : List Bool}
    (hp : p ∈ contourAddresses T) (b : Bool) :
    (contourEdgeVisits T)[(contourEdgeVisits T).idxOf (p,b)]? = some (p,b) := by
  rw [List.getElem?_eq_getElem (contourIdxOf_lt hp b),List.getElem_idxOf]

private theorem contourEntering_lt_returning (T : AngleTree) {p : List Bool}
    (hp : p ∈ contourAddresses T) :
    (contourEdgeVisits T).idxOf (p,true) < (contourEdgeVisits T).idxOf (p,false) := by
  apply lt_of_le_of_ne (contourEntering_le_returning T hp)
  intro h
  have he := contourVisitIdx_getElem? hp true
  rw [h,contourVisitIdx_getElem? hp false] at he
  have hB : false = true := congrArg Prod.snd (Option.some.inj he)
  cases hB

private theorem contourEdgeHeight_at_other_visit (T : AngleTree) (i : Fin (contourEdgeVisits T).length)
    (p : List Bool) (hp : p ∈ contourAddresses T) {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1)
    (hne : p ≠ ((contourEdgeVisits T).get i).1) :
    contourEdgeHeight T p ((i.val:ℝ)+θ) =
      if p <+: ((contourEdgeVisits T).get i).1 then 1 else 0 := by
  classical
  let l := contourEdgeVisits T
  let q := l.get i
  let a := l.idxOf (p,true)
  let b := l.idxOf (p,false)
  let x := (i.val:ℝ)+θ
  have hq : l[i.val]? = some q := List.getElem?_eq_getElem i.isLt
  have hneIdx (d : Bool) : l.idxOf (p,d) ≠ i.val := by
    intro he
    have h := contourVisitIdx_getElem? hp d
    change l[l.idxOf (p,d)]? = some (p,d) at h
    rw [he,hq] at h
    exact hne (congrArg Prod.fst (Option.some.inj h).symm)
  obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T p).mp hp)
  have hBound : a ≤ i.val ∧ i.val ≤ b ↔ p <+: q.1 :=
    contourEdgeVisits_subtree_indices hU hq
  have hOrder : a ≤ b := contourEntering_le_returning T hp
  change contourRamp a x-contourRamp b x = if p <+: q.1 then 1 else 0
  split_ifs with h
  · obtain ⟨hl,hr⟩ := hBound.mpr h
    have ha : a < i.val := lt_of_le_of_ne hl (hneIdx true)
    have hb : i.val < b := lt_of_le_of_ne hr (hneIdx false).symm
    rw [contourRamp_one (show (a:ℝ)+1 ≤ x by
      have ha' : (a:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ha)
      dsimp [x]
      linarith only [ha',hθ.1]),
      contourRamp_zero (show x ≤ (b:ℝ) by
        have hb' : (i.val:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hb)
        dsimp [x]
        linarith only [hb',hθ.2]),sub_zero]
  · by_cases ha : i.val < a
    · have ha' : (i.val:ℝ)+1 ≤ (a:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ha)
      have hx : x ≤ (a:ℝ) := by
        dsimp [x]
        linarith only [ha',hθ.2]
      rw [contourRamp_zero hx,contourRamp_zero (hx.trans (Nat.cast_le.mpr hOrder)),sub_zero]
    · have hb : b < i.val := lt_of_not_ge fun hi => h (hBound.mp ⟨le_of_not_gt ha,hi⟩)
      have hb' : (b:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hb)
      have hx : (b:ℝ)+1 ≤ x := by
        dsimp [x]
        linarith only [hb',hθ.1]
      have ha' : (a:ℝ)+1 ≤ x := (add_le_add_left (Nat.cast_le.mpr hOrder) 1).trans hx
      rw [contourRamp_one hx,contourRamp_one ha',sub_self]

private theorem contourEdgeHeight_at_own_visit (T : AngleTree) (i : Fin (contourEdgeVisits T).length)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    let q := (contourEdgeVisits T).get i
    contourEdgeHeight T q.1 ((i.val:ℝ)+θ) = if q.2 then θ else 1-θ := by
  let l := contourEdgeVisits T
  let q := l.get i
  let a := l.idxOf (q.1,true)
  let b := l.idxOf (q.1,false)
  have hMem : q.1 ∈ contourAddresses T := Finset.mem_image.mpr
    ⟨q,List.mem_toFinset.mpr (List.getElem_mem i.isLt),rfl⟩
  have hIdx : l.idxOf q = i.val := (contourEdgeVisits_nodup T).idxOf_getElem i.val i.isLt
  have hLt : a < b := contourEntering_lt_returning T hMem
  change contourRamp a ((i.val:ℝ)+θ)-contourRamp b ((i.val:ℝ)+θ) = if q.2 then θ else 1-θ
  cases he : q.2
  · have hq : q = (q.1,false) := Prod.ext rfl he
    rw [hq] at hIdx
    have hB : b = i.val := hIdx
    have ha : (a:ℝ)+1 ≤ (i.val:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (hLt.trans_le hB.le))
    rw [contourRamp_one (ha.trans (le_add_of_nonneg_right hθ.1)),hB,contourRamp_step _ hθ]
    rfl
  · have hq : q = (q.1,true) := Prod.ext rfl he
    rw [hq] at hIdx
    have hA : a = i.val := hIdx
    have hb : (i.val:ℝ)+1 ≤ (b:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (hA.symm.le.trans_lt hLt))
    have hx : (i.val:ℝ)+θ ≤ (b:ℝ) := by linarith only [hb,hθ.2]
    rw [contourRamp_zero hx,hA,contourRamp_step _ hθ,sub_zero]
    rfl

private theorem contour_proper_prefix_card {T : AngleTree} {q : List Bool}
    (hq : q ∈ contourAddresses T) :
    ((contourAddresses T).erase q |>.filter (fun p => p <+: q)).card = q.length := by
  classical
  let W := ((contourAddresses T).erase q).filter (fun p => p <+: q)
  let S := Finset.range q.length
  let f := fun n : ℕ => q.take n
  have hEq : S.image f = W := by
    ext p
    simp only [W,S,Finset.mem_image,Finset.mem_range,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨n,hn,rfl⟩
      have hp : f n <+: q := ⟨q.drop n,List.take_append_drop _ _⟩
      have hn' : (f n).length = n := by
        simp only [f,List.length_take,Nat.min_eq_left hn.le]
      exact ⟨⟨fun he => hn.ne (hn'.symm.trans (congrArg List.length he)),
        contourAddresses_prefix hp hq⟩,hp⟩
    · rintro ⟨⟨hne,_⟩,hp⟩
      refine ⟨p.length,lt_of_le_of_ne hp.length_le (fun h => hne (hp.eq_of_length h)),?_⟩
      exact (List.prefix_iff_eq_take.mp hp).symm
  have hInj : InjOn f (↑S : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hl := congrArg List.length he
    simpa only [f,List.length_take,Nat.min_eq_left hi'.le,Nat.min_eq_left hj'.le] using hl
  change W.card = q.length
  rw [←hEq,Finset.card_image_iff.mpr hInj,Finset.card_range]

/-- On the original i-th directed traversal the physical combinatorial
height is the addressed parent's depth plus the traversed part of the
edge. The exact interpolation is the height in Budd–Curien §6. -/
theorem contourHeightAt_step (T : AngleTree) (i : Fin (contourEdgeVisits T).length)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) :
    let q := (contourEdgeVisits T).get i
    contourHeightAt T ((i.val:ℝ)+θ) =
      (q.1.length:ℝ) + if q.2 then θ else 1-θ := by
  classical
  let q := (contourEdgeVisits T).get i
  let x := (i.val:ℝ)+θ
  let A := (contourAddresses T).erase q.1
  let W := A.filter (fun p => p <+: q.1)
  have hq : q.1 ∈ contourAddresses T := Finset.mem_image.mpr
    ⟨q,List.mem_toFinset.mpr (List.getElem_mem i.isLt),rfl⟩
  have hCount : W.card = q.1.length := contour_proper_prefix_card hq
  have hSum : ∑ p ∈ A, contourEdgeHeight T p x = (q.1.length:ℝ) := by
    calc
      _ = ∑ p ∈ W, (1:ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        obtain ⟨hNe,hMem⟩ := Finset.mem_erase.mp hp
        exact contourEdgeHeight_at_other_visit T i p hMem hθ hNe
      _ = _ := by simp [hCount]
  calc
    _ = (∑ p ∈ A, contourEdgeHeight T p x) + contourEdgeHeight T q.1 x :=
      (Finset.sum_erase_add (contourAddresses T) (fun p => contourEdgeHeight T p x) hq).symm
    _ = _ := by
      rw [hSum]
      exact congrArg ((q.1.length:ℝ)+·) (contourEdgeHeight_at_own_visit T i hθ)

/-- The exact stack just before the visit with the given integer index. -/
def contourGridOpenEdges (T : AngleTree) (j : ℕ) : Finset (List Bool) :=
  (contourAddresses T).filter fun p =>
    (contourEdgeVisits T).idxOf (p,true) < j ∧ j ≤ (contourEdgeVisits T).idxOf (p,false)

/-- At an original contour grid time each edge contributes either one, if
its pair surrounds that time, or zero. -/
theorem contourHeightAt_grid_eq_openEdges (T : AngleTree) (j : ℕ) :
    contourHeightAt T (j : ℝ) = ((contourGridOpenEdges T j).card : ℝ) := by
  classical
  unfold contourHeightAt contourGridOpenEdges
  have hCard (A : Finset (List Bool)) : (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hCard, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  let a := (contourEdgeVisits T).idxOf (p,true)
  let b := (contourEdgeVisits T).idxOf (p,false)
  have hab : a ≤ b := contourEntering_le_returning T hp
  change contourRamp a (j : ℝ) - contourRamp b (j : ℝ) =
    if a < j ∧ j ≤ b then 1 else 0
  by_cases hA : a < j
  · have hEnter : (a : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hA)
    rw [contourRamp_one hEnter]
    by_cases hB : j ≤ b
    · rw [contourRamp_zero (Nat.cast_le.mpr hB), if_pos ⟨hA,hB⟩, sub_zero]
    · have hExit : (b : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge hB))
      rw [contourRamp_one hExit, if_neg (fun h => hB h.2), sub_self]
  · have hja := Nat.le_of_not_gt hA
    rw [contourRamp_zero (Nat.cast_le.mpr hja),
      contourRamp_zero (Nat.cast_le.mpr (hja.trans hab)), if_neg (fun h => hA h.1), sub_zero]

/-- The original complete entry and return windows are laminar. -/
theorem contourEdgeVisits_entry_return_nested (T : AngleTree)
    {p q : List Bool} (hp : p ∈ contourAddresses T) (hq : q ∈ contourAddresses T)
    (hA : (contourEdgeVisits T).idxOf (p,true) ≤ (contourEdgeVisits T).idxOf (q,true))
    (hB : (contourEdgeVisits T).idxOf (q,true) ≤ (contourEdgeVisits T).idxOf (p,false)) :
    (contourEdgeVisits T).idxOf (q,false) ≤ (contourEdgeVisits T).idxOf (p,false) := by
  obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T p).mp hp)
  have hPrefix := (contourEdgeVisits_subtree_indices hU (contourVisitIdx_getElem? hq true)).mp
    ⟨hA,hB⟩
  exact ((contourEdgeVisits_subtree_indices hU (contourVisitIdx_getElem? hq false)).mpr hPrefix).2

private theorem contour_time_in_step {L : ℕ} (hL : 0 < L) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) (L:ℝ)) :
    ∃ (i : Fin L) (θ : ℝ), θ ∈ Icc (0:ℝ) 1 ∧ x = (i.val:ℝ)+θ := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · let n := Nat.floor x
    have hFloor : (n:ℝ) ≤ x := Nat.floor_le hx.1
    have hi : n < L := Nat.cast_lt.mp (hFloor.trans_lt h)
    have hNext : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    exact ⟨⟨n,hi⟩,x-(n:ℝ),⟨sub_nonneg.mpr hFloor,by linarith only [hNext]⟩,by simp⟩
  · have hi : L-1 < L := by omega
    refine ⟨⟨L-1,hi⟩,1,⟨zero_le_one,le_rfl⟩,?_⟩
    rw [h,Nat.cast_sub (by omega)]
    simp

/-- On an interval with integer endpoints, any lower bound at all the
integer times is a lower bound throughout the physical contour interval. -/
theorem contourHeightAt_ge_of_grid (T : AngleTree) {s t : ℕ} {K x : ℝ}
    (ht : t ≤ (contourEdgeVisits T).length) (hx : x ∈ Icc (s : ℝ) (t : ℝ))
    (h : ∀ j : ℕ, s ≤ j → j ≤ t → K ≤ contourHeightAt T (j : ℝ)) :
    K ≤ contourHeightAt T x := by
  have hD : 0 < (contourEdgeVisits T).length := by
    have hh := contourEdgeVisits_length_add_two T
    have hn := T.numLeaves_pos
    omega
  obtain ⟨i,θ,hθ,he⟩ := contour_time_in_step hD
    ⟨(Nat.cast_nonneg s).trans hx.1,hx.2.trans (Nat.cast_le.mpr ht)⟩
  have hS : (s : ℝ) ≤ (i.val : ℝ) + θ := he ▸ hx.1
  have hT : (i.val : ℝ) + θ ≤ (t : ℝ) := he ▸ hx.2
  rcases eq_or_ne θ 0 with rfl | h0
  · rw [add_zero] at he hS hT
    rw [he]
    exact h i.val (Nat.cast_le.mp hS) (Nat.cast_le.mp hT)
  rcases eq_or_ne θ 1 with rfl | h1
  · have hGrid : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; rfl
    rw [he,← hGrid]
    exact h (i.val+1) (Nat.cast_le.mp (hGrid ▸ hS)) (Nat.cast_le.mp (hGrid ▸ hT))
  have hs : s ≤ i.val := by
    by_contra! hn
    have hCast : (i.val : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
    linarith only [hCast,hS,lt_of_le_of_ne hθ.2 h1]
  have ht' : i.val + 1 ≤ t := by
    by_contra! hn
    have hCast : (t : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr (by omega)
    linarith only [hCast,hT,lt_of_le_of_ne hθ.1 (Ne.symm h0)]
  have hL := h i.val hs (Nat.le_of_succ_le ht')
  have hR := h (i.val+1) (hs.trans (Nat.le_succ _)) ht'
  rw [← add_zero (i.val : ℝ),contourHeightAt_step T i ⟨le_rfl,zero_le_one⟩] at hL
  rw [Nat.cast_succ,contourHeightAt_step T i ⟨zero_le_one,le_rfl⟩] at hR
  rw [he,contourHeightAt_step T i hθ]
  by_cases hz : ((contourEdgeVisits T).get i).2 = true
  · rw [ite_eq_left hz, add_zero] at hL
    rw [ite_eq_left hz]
    exact hL.trans (le_add_of_nonneg_right hθ.1)
  · rw [ite_eq_right hz, sub_self, add_zero] at hR
    rw [ite_eq_right hz]
    exact hR.trans (le_add_of_nonneg_right (sub_nonneg.mpr hθ.2))

/-- The actual DFS height before scaling the vertical coordinate, read
at the original rescaled unit contour time. -/
def finiteContourHeightPath (t : FiniteTree) : C(I,ℝ) :=
  ⟨fun s => contourHeightAt (decode t.1 t.2) (((finiteContourEdgeVisits t).length:ℝ)*(s:ℝ)),
    (continuous_contourHeightAt _).comp (continuous_const.mul continuous_subtype_val)⟩

/-- The uniform norm of the original height path equals the exact tree
height key in the radius-two window count. -/
theorem norm_finiteContourHeightPath (t : FiniteTree) :
    ‖finiteContourHeightPath t‖ = (contourStackHeight (decode t.1 t.2):ℝ) := by
  let T := decode t.1 t.2
  let L := (contourEdgeVisits T).length
  let H := contourStackHeight T
  have hL_count : L = 4*t.1.numLeaves-2 := finiteContourEdgeVisits_length t
  have hN := t.1.numLeaves_pos
  have hL : 0 < L := by omega
  have hLr : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (Nat.cast_nonneg H)).mpr
    intro s
    let x := (L:ℝ)*(s:ℝ)
    have hx : x ∈ Icc (0:ℝ) (L:ℝ) := ⟨mul_nonneg hLr.le s.property.1,by
      simpa only [x,mul_one] using mul_le_mul_of_nonneg_left s.property.2 hLr.le⟩
    obtain ⟨i,θ,hθ,hTime⟩ := contour_time_in_step hL hx
    let q := (contourEdgeVisits T).get i
    have hq : q.1 ∈ contourAddresses T := Finset.mem_image.mpr
      ⟨q,List.mem_toFinset.mpr (List.getElem_mem i.isLt),rfl⟩
    have hDepth : q.1.length+1 ≤ H := Finset.le_sup (f:=fun p => p.length+1) hq
    have hDepth' : (q.1.length:ℝ)+1 ≤ (H:ℝ) := by exact_mod_cast hDepth
    change ‖contourHeightAt T x‖ ≤ (H:ℝ)
    rw [hTime,contourHeightAt_step T i hθ]
    change ‖(q.1.length:ℝ)+ (if q.2 then θ else 1-θ)‖ ≤ (H:ℝ)
    have hm : (if q.2 then θ else 1-θ) ∈ Icc (0:ℝ) 1 := by
      cases q.2
      · exact ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
      · exact hθ
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) hm.1)]
    linarith only [hm.2,hDepth']
  · have hRoot : ([],true) ∈ contourEdgeVisits T := by
      cases T <;> simp [contourEdgeVisits]
    have hNonempty : (contourAddresses T).Nonempty :=
      ⟨[],Finset.mem_image.mpr ⟨([],true),List.mem_toFinset.mpr hRoot,rfl⟩⟩
    obtain ⟨p,hp,hMax⟩ := Finset.exists_max_image _ (fun p : List Bool => p.length+1) hNonempty
    have he : p.length+1 = H := le_antisymm (Finset.le_sup (f:=fun p => p.length+1) hp)
      (Finset.sup_le fun _ h => hMax _ h)
    let k := (contourEdgeVisits T).idxOf (p,true)
    have hk : k < L := contourIdxOf_lt hp true
    let i : Fin L := ⟨k,hk⟩
    have hkr : (k:ℝ)+1 ≤ (L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    let s : I := ⟨((k:ℝ)+1)/(L:ℝ),⟨by positivity,(div_le_iff₀ hLr).mpr
      (by simpa only [one_mul] using hkr)⟩⟩
    have hTime : (L:ℝ)*(s:ℝ) = (k:ℝ)+1 := by dsimp [s]; field_simp [hLr.ne']
    have hq : (contourEdgeVisits T).get i = (p,true) := List.getElem_idxOf hk
    have hEval : finiteContourHeightPath t s = (H:ℝ) := by
      change contourHeightAt T ((L:ℝ)*(s:ℝ)) = (H:ℝ)
      rw [hTime]
      change contourHeightAt T ((i.val:ℝ)+1) = (H:ℝ)
      rw [contourHeightAt_step T i ⟨zero_le_one,le_rfl⟩,hq]
      simpa only [Nat.cast_add,Nat.cast_one,ite_true] using congrArg (fun n : ℕ => (n:ℝ)) he
    have hNorm := ContinuousMap.norm_coe_le_norm (finiteContourHeightPath t) s
    rwa [hEval,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg H)] at hNorm

/-- The literal scaled height of the finite source in (43) and (68).
There are `numLeaves + 1` original leaves including the implicit root. -/
def finiteNormalizedContourHeight (t : FiniteTree) : C(I,ℝ) :=
  (Real.sqrt ((t.1.numLeaves:ℝ)+1))⁻¹ • finiteContourHeightPath t

theorem norm_finiteNormalizedContourHeight (t : FiniteTree) :
    ‖finiteNormalizedContourHeight t‖ =
      (contourStackHeight (decode t.1 t.2):ℝ) / Real.sqrt ((t.1.numLeaves:ℝ)+1) := by
  have hs : 0 ≤ Real.sqrt ((t.1.numLeaves:ℝ)+1) := Real.sqrt_nonneg _
  rw [finiteNormalizedContourHeight,norm_smul,norm_finiteContourHeightPath,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hs),div_eq_mul_inv,mul_comm]

private theorem contour_visits_ignore_angles (s : Shape) (x y : Coordinates s) :
    contourEdgeVisits (decode s x) = contourEdgeVisits (decode s y) := by
  induction s with
  | nil => rfl
  | node a L R ihL ihR =>
    cases a
    simp only [decode,contourEdgeVisits]
    rw [ihL (leftCoordinates L R x) (leftCoordinates L R y),
      ihR (rightCoordinates L R x) (rightCoordinates L R y)]

/-- The original finite visit list depends on the physical binary shape. -/
theorem finiteContourEdgeVisits_ignore_angles (s : Shape) (x y : Coordinates s) :
    finiteContourEdgeVisits ⟨s,x⟩ = finiteContourEdgeVisits ⟨s,y⟩ :=
  contour_visits_ignore_angles s x y

/-- The normalized finite lifetime changes only when the ordered
physical shape changes. -/
theorem finiteNormalizedContourHeight_ignore_angles (s : Shape) (x y : Coordinates s) :
    finiteNormalizedContourHeight ⟨s,x⟩ = finiteNormalizedContourHeight ⟨s,y⟩ := by
  ext u
  have hh := contour_visits_ignore_angles s x y
  simp only [finiteNormalizedContourHeight,finiteContourHeightPath,ContinuousMap.coe_smul,
    ContinuousMap.coe_mk,Pi.smul_apply,smul_eq_mul,finiteContourEdgeVisits,
    contourHeightAt,contourAddresses,contourEdgeHeight,hh]

/-- The discrete source height has the Borel law of continuous paths
with the uniform topology. Its shape cells give measurable sections. -/
theorem measurable_finiteNormalizedContourHeight :
    @Measurable FiniteTree C(I,ℝ) inferInstance (borel C(I,ℝ)) finiteNormalizedContourHeight := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  let z : Coordinates s := fun _ => (0,0)
  have he : (fun x : Coordinates s => finiteNormalizedContourHeight ⟨s,x⟩) =
      fun _ => finiteNormalizedContourHeight ⟨s,z⟩ :=
    funext fun x => finiteNormalizedContourHeight_ignore_angles s x z
  change Measurable (fun x : Coordinates s => finiteNormalizedContourHeight ⟨s,x⟩)
  rw [he]
  exact measurable_const

/-- Uniform convergence of the actual normalized source height implies
the sublinear stack error used in (75). The normalization counts the
implicit root leaf exactly as in (68). -/
theorem tendsto_contourStackHeight_ratio_of_normalized_height
    (t : ℕ → FiniteTree) (hSize : Tendsto (fun n => (t n).1.numLeaves) atTop atTop)
    (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (t n)) atTop (𝓝 C)) :
    Tendsto (fun n => (contourStackHeight (decode (t n).1 (t n).2):ℝ) /
      ((t n).1.numLeaves:ℝ)) atTop (𝓝 0) := by
  let N (n : ℕ) := ((t n).1.numLeaves:ℝ)
  let S (n : ℕ) := Real.sqrt (N n+1)
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hSize
  have hS : Tendsto S atTop atTop := Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 hN)
  have hInvN : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hInvS : Tendsto (fun n => (S n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hS
  have hOne : Tendsto (fun n => 1+(N n)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add hInvN
  have hLim : Tendsto (fun n => ‖finiteNormalizedContourHeight (t n)‖ *
      (S n)⁻¹ * (1+(N n)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hHeight.norm.mul hInvS).mul hOne
  apply hLim.congr
  intro n
  let H := (contourStackHeight (decode (t n).1 (t n).2):ℝ)
  have hP : 0 < N n := Nat.cast_pos.mpr (t n).1.numLeaves_pos
  have hQ : 0 < S n := Real.sqrt_pos.mpr (by linarith only [hP])
  have hSq : (S n)^2 = N n+1 := Real.sq_sqrt (by linarith only [hP])
  rw [norm_finiteNormalizedContourHeight]
  change H / S n * (S n)⁻¹ * (1+(N n)⁻¹) = H / N n
  calc
    _ = H / (S n)^2 * ((N n+1)/N n) := by field_simp
    _ = _ := by
      rw [hSq]
      have hP₁ : N n+1 ≠ 0 := by linarith only [hP]
      field_simp

/-- The actual source height limit supplies the normalized lower
count of complete radius-two vertices for every fixed time interval. -/
theorem eventually_finiteContour_radius_two_complete_fraction_of_normalized_height
    (t : ℕ → FiniteTree) (hSize : Tendsto (fun n => (t n).1.numLeaves) atTop atTop)
    (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (t n)) atTop (𝓝 C))
    (s u : I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ G : Finset (Vertex (.inl (t n))),
      (u:ℝ)-(s:ℝ)-ε ≤ (G.card:ℝ)/(2*((t n).1.numLeaves:ℝ)) ∧
      ∀ v ∈ G, ∀ e : Edge (.inl (t n)), finiteContourEdgeWithinTwo (t n) v e →
        finiteContourEdgeFullyVisited (t n) e s u := by
  let N (n : ℕ) := ((t n).1.numLeaves:ℝ)
  let H (n : ℕ) := (contourStackHeight (decode (t n).1 (t n).2):ℝ)
  let error (n : ℕ) := (16*H n+2)/(2*N n)
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hSize
  have hInv : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN
  have hRat := tendsto_contourStackHeight_ratio_of_normalized_height t hSize C hHeight
  have hLim : Tendsto (fun n => 8*(H n/N n)+(N n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using (hRat.const_mul (8:ℝ)).add hInv
  have hE : Tendsto error atTop (𝓝 0) := hLim.congr (fun n => by
    have hP : 0 < N n := Nat.cast_pos.mpr (t n).1.numLeaves_pos
    change 8*(H n/N n)+(N n)⁻¹ = (16*H n+2)/(2*N n)
    field_simp
    ring)
  filter_upwards [hE.eventually_lt_const hε] with n hn
  have hPos : 0 < N n := Nat.cast_pos.mpr (t n).1.numLeaves_pos
  have hD : 0 < 2*N n := mul_pos (by norm_num) hPos
  have hn' : 16*H n+2 < ε*(2*N n) := (div_lt_iff₀ hD).mp hn
  obtain ⟨G,hCard,hV⟩ := finiteContour_radius_two_complete_vertices (t n) s u
  refine ⟨G, (le_div_iff₀ hD).mpr ?_, hV⟩
  change 2*N n*((u:ℝ)-(s:ℝ)) ≤ (G.card:ℝ)+16*H n+2 at hCard
  nlinarith only [hn',hCard]

end WP.V5.Brownian.BC
