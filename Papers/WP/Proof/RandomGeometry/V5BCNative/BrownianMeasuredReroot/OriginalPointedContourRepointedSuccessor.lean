import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourContractedVertexCycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualCutLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedDyck

/-! The original decreasing edge is the true first-lower successor
in the re-pointed red contour. Its first departure from the cut side
is exactly the low endpoint's actual incoming corner. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "C" => c.diagonalContractionRotation p r
local notation "Rotation" => c.vertexRotation p
local notation "Red" => c.repointedContourCycle p r
local notation "Cut" => c.splitDualCut p r m hN hV root hRoot
local notation "Down" => c.repointedDescends r
local notation "G" => c.contour.successorGraph

private theorem flipped_dart_not_down (d : DD) : ¬ Down (dartFlip d.val) := by
  intro h
  have hD := d.property
  unfold repointedDescends at h hD
  rw [show dartFlip (dartFlip d.val) = d.val from (dartFlip : Equiv.Perm D).left_inv d.val] at h
  omega

private theorem inverseContraction_of_up (a : D) (ha : ¬ Down a) :
    (C).symm a = (Rotation).symm a := by
  apply (C).injective
  rw [(C).apply_symm_apply]
  have hV : Rotation ((Rotation).symm a) = a := (Rotation).apply_symm_apply a
  rw [c.diagonalContractionRotation_of_up p r _ (hV.symm ▸ ha),hV]

private theorem redStep_firstReturn : by
    classical
    exact firstReturnPerm (C).symm (Down) = Red := by
  classical
  rw [firstReturnPerm_symm,c.diagonalContractionRotation_firstReturn p r,Equiv.symm_symm]

private theorem low_vertex_not_point (d : DD) (hD : 0 < c.dualLow r d) :
    c.dartVertex (dartFlip d.val) ≠ r := by
  intro h
  rw [dualLow,h,SimpleGraph.dist_self] at hD
  omega

include hRoot in
private theorem cut_exit_hits_host (d u : DD) (hD : 0 < c.dualLow r d)
    (hU : Cut d u.val) (hAfter : ¬ Cut d ((Red) u).val) :
    (Red) u = c.incomingHostCorner p r m hN hV (dartFlip d.val) (low_vertex_not_point c r d hD) := by
  classical
  let T : D → D := (C).symm
  let a := dartFlip d.val
  obtain ⟨k,hk,hReturn,hEarlier⟩ := firstReturnPerm_exists_first (C).symm (Down) u
  rw [redStep_firstReturn c p r] at hReturn
  have hRet : (T^[k]) u.val = ((Red) u).val := by
    simpa only [T,Equiv.Perm.coe_pow] using hReturn
  have hPre (j : ℕ) (hj : 0 < j) (hk' : j < k) : ¬ Down ((T^[j]) u.val) := by
    simpa only [T,Equiv.Perm.coe_pow] using hEarlier j hj hk'
  let bad : ℕ → Prop := fun i => ¬ Cut d ((T^[i]) u.val)
  have hHas : ∃ j, bad j := ⟨k,by simpa only [bad,hRet] using hAfter⟩
  let j := Nat.find hHas
  have hj : j ≤ k := Nat.find_min' hHas (by simpa only [bad,hRet] using hAfter)
  have hjPos : 0 < j := by
    by_contra hn
    have hz : j = 0 := Nat.eq_zero_of_not_pos hn
    have hb : bad j := Nat.find_spec hHas
    rw [hz] at hb
    exact hb hU
  let z := (T^[j-1]) u.val
  let y := (T^[j]) u.val
  have hZ : Cut d z := by
    by_contra h
    have hle : j ≤ j-1 := Nat.find_min' hHas h
    omega
  have hY : ¬ Cut d y := Nat.find_spec hHas
  have hStep : T z = y := by
    change T ((T^[j-1]) u.val) = (T^[j]) u.val
    exact (Function.iterate_succ_apply' T (j-1) u.val).symm.trans
      (congrArg (fun i : ℕ => (T^[i]) u.val) (show (j-1).succ = j by omega))
  have hCY : C y = z := by rw [←hStep]; exact (C).apply_symm_apply z
  have hYNe : y ≠ d.val := by
    intro h
    apply hY
    rw [h]
    exact (c.splitDualCut_selected p r m hN hV root hRoot d hD).1
  have hYa : y = a := by
    by_contra h
    have hc := c.splitDualCut_contractedRotation_of_other p r m hN hV root hRoot d y hD hYNe h
    rw [hCY] at hc
    exact hY (hc.mp hZ)
  have hjk : j < k := by
    rcases lt_or_eq_of_le hj with h | h
    · exact h
    · have he : a = ((Red) u).val := hYa.symm.trans (by simpa only [y,h] using hRet)
      have hDown : Down a := by
        rw [he]
        exact ((Red) u).property
      exact (flipped_dart_not_down c r d hDown).elim
  have hScan (i : ℕ) (hi : j+i ≤ k) :
      (T^[j+i]) u.val = (((Rotation).symm : D → D)^[i]) a := by
    induction i with
    | zero => exact hYa
    | succ i ih =>
      rw [Nat.add_succ,Function.iterate_succ_apply',Function.iterate_succ_apply',
        ←ih (by omega)]
      exact inverseContraction_of_up c p r _ (hPre (j+i) (by omega) (by omega))
  have hSum : j + (k-j) = k := by omega
  have hHit : (((Rotation).symm : D → D)^[k-j]) a = ((Red) u).val := by
    have h := hScan (k-j) (by omega)
    rw [hSum,hRet] at h
    exact h.symm
  have hNot (i : ℕ) (hi : i < k-j) : ¬ Down ((((Rotation).symm : D → D)^[i]) a) := by
    rw [←hScan i (by omega)]
    exact hPre (j+i) (by omega) (by omega)
  exact (c.incomingHostCorner_eq_of_first p r m hN hV a (low_vertex_not_point c r d hD)
    ((Red) u) (k-j) hHit hNot).symm

include hRoot in
/-- The original black edge ending above the new distinguished vertex
hits exactly the first red corner with one lower label, in the actual
recovered contour order. -/
theorem repointedContour_firstLower (d : DD) (hD : 0 < c.dualLow r d) :
    let e := c.incomingHostCorner p r m hN hV (dartFlip d.val) (low_vertex_not_point c r d hD)
    ∃ j : ℕ, 0 < j ∧ j < n ∧ ((Red : DD → DD)^[j]) d = e ∧
      (G).dist (c.dartVertex e.val) r = c.dualLow r d ∧
      ∀ k < j, c.dualLow r d < (G).dist (c.dartVertex (((Red : DD → DD)^[k]) d).val) r := by
  classical
  let e := c.incomingHostCorner p r m hN hV (dartFlip d.val) (low_vertex_not_point c r d hD)
  have hLow : (G).dist (c.dartVertex e.val) r = c.dualLow r d := by
    change (G).dist (c.dartVertex e.val) r = (G).dist (c.dartVertex (dartFlip d.val)) r
    rw [c.incomingHostCorner_vertex p r m hN hV]
  have he : e ≠ d := by
    intro h
    rw [h] at hLow
    have hHigh : (G).dist (c.dartVertex d.val) r = c.dualLow r d + 1 := d.property.symm
    omega
  have hCycle := c.repointedContourCycle_single_orbit p r m hN hV root hRoot d e
  obtain ⟨j,hj,hHit⟩ := hCycle.exists_pow_eq'
  rw [c.repointedContourCycle_orderOf p r m hN hV root hRoot d] at hj
  let U : DD → DD := Red
  have hEx : ∃ t, (U^[t]) d = e := ⟨j,by simpa only [U,Equiv.Perm.coe_pow] using hHit⟩
  let k := Nat.find hEx
  have hK : (U^[k]) d = e := Nat.find_spec hEx
  have hKlt : k < n := lt_of_le_of_lt
    (Nat.find_min' hEx (by simpa only [U,Equiv.Perm.coe_pow] using hHit)) hj
  have hKpos : 0 < k := by
    by_contra hn
    have hz : k = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz] at hK
    exact he hK.symm
  have hMem (i : ℕ) (hi : i < k) : Cut d ((U^[i]) d).val := by
    induction i with
    | zero => exact (c.splitDualCut_selected p r m hN hV root hRoot d hD).1
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      by_contra hn
      have h := cut_exit_hits_host c p r m hN hV root hRoot d ((U^[i]) d) hD
        (ih (by omega)) hn
      have hHit' : (U^[i+1]) d = e := by simpa only [Function.iterate_succ_apply'] using h
      exact (Nat.not_lt_of_ge (Nat.find_min' hEx hHit')) hi
  refine ⟨k,hKpos,hKlt,hK,hLow,?_⟩
  intro j hj
  exact c.splitDualCut_decreasing_above_lower_endpoint p r m hN hV root hRoot d
    ((U^[j]) d) hD (hMem j hj)


private theorem before_first_true (P : ℕ → Prop) (k : ℕ) (h₀ : ¬ P 0) (hk : P k) :
    ∃ j, 0 < j ∧ j ≤ k ∧ ¬ P (j-1) ∧ P j := by
  classical
  have hEx : ∃ j, P j := ⟨k,hk⟩
  let j := Nat.find hEx
  have hj : P j := Nat.find_spec hEx
  have hPos : 0 < j := by
    by_contra hn
    have hZ : j = 0 := Nat.eq_zero_of_not_pos hn
    rw [hZ] at hj
    exact h₀ hj
  refine ⟨j,hPos,Nat.find_min' hEx hk,?_,hj⟩
  intro h
  have hMin : j ≤ j-1 := Nat.find_min' hEx h
  omega

include hN hV hRoot in
private theorem cut_enter_hits_selected (d u : DD) (hD : 0 < c.dualLow r d)
    (hU : ¬ Cut d u.val) (hAfter : Cut d ((Red) u).val) :
    (Red) u = d := by
  classical
  let T : D → D := (C).symm
  obtain ⟨k,hk,hReturn,hEarlier⟩ := firstReturnPerm_exists_first (C).symm (Down) u
  rw [redStep_firstReturn c p r] at hReturn
  have hRet : (T^[k]) u.val = ((Red) u).val := by
    simpa only [T,Equiv.Perm.coe_pow] using hReturn
  have hPre (j : ℕ) (hj : 0 < j) (hk' : j < k) : ¬ Down ((T^[j]) u.val) := by
    simpa only [T,Equiv.Perm.coe_pow] using hEarlier j hj hk'
  obtain ⟨j,hjPos,hjk,hBefore,hHit⟩ := before_first_true
    (fun i => Cut d ((T^[i]) u.val)) k hU (hRet.symm ▸ hAfter)
  let z := (T^[j-1]) u.val
  let y := (T^[j]) u.val
  have hStep : T z = y := by
    change T ((T^[j-1]) u.val) = (T^[j]) u.val
    exact (Function.iterate_succ_apply' T (j-1) u.val).symm.trans
      (congrArg (fun i : ℕ => (T^[i]) u.val) (show (j-1).succ = j by omega))
  have hCY : C y = z := by rw [←hStep]; exact (C).apply_symm_apply z
  have hYNe : y ≠ dartFlip d.val := by
    intro h
    change Cut d y at hHit
    rw [h] at hHit
    exact (c.splitDualCut_selected p r m hN hV root hRoot d hD).2 hHit
  have hYd : y = d.val := by
    by_contra hn
    have hCut := c.splitDualCut_contractedRotation_of_other p r m hN hV root hRoot d y hD hn hYNe
    rw [hCY] at hCut
    exact hBefore (hCut.mpr hHit)
  have hEq : j = k := by
    rcases lt_or_eq_of_le hjk with hj | hj
    · have hDown : Down ((T^[j]) u.val) := by
        change Down y
        rw [hYd]
        exact d.property
      exact (hPre j hjPos hj hDown).elim
    · exact hj
  apply Subtype.ext
  exact hRet.symm.trans (by simpa only [y,hEq] using hYd)

include hN hV hRoot in
private theorem redContour_no_earlier_return (d : DD) (i : ℕ) (hi : 0 < i) (hi' : i < n) :
    (((Red : DD → DD)^[i]) d) ≠ d := by
  intro h
  have hp : (Red^i) d = d := by simpa only [Equiv.Perm.coe_pow] using h
  have hOne : Red^i = 1 := by
    apply Equiv.ext
    intro e
    obtain ⟨j,hj⟩ :=
      (c.repointedContourCycle_single_orbit p r m hN hV root hRoot d e).exists_nat_pow_eq
    rw [←hj,←Equiv.Perm.mul_apply,←pow_add,add_comm i j,pow_add,Equiv.Perm.mul_apply,hp,
      Equiv.Perm.one_apply]
  have hDiv := orderOf_dvd_of_pow_eq_one hOne
  rw [c.repointedContourCycle_orderOf p r m hN hV root hRoot d] at hDiv
  exact (Nat.not_le_of_gt hi') (Nat.le_of_dvd hi hDiv)

include hRoot in
/-- Along the actual recovered red contour the away region consists
exactly of the consecutive red corners before the selected black
edge's first lower endpoint. -/
theorem repointedContour_blackCut_interval (d : DD) (hD : 0 < c.dualLow r d) :
    let e := c.incomingHostCorner p r m hN hV (dartFlip d.val) (low_vertex_not_point c r d hD)
    ∃ j : ℕ, 0 < j ∧ j < n ∧ ((Red : DD → DD)^[j]) d = e ∧
      ∀ k < n, Cut d (((Red : DD → DD)^[k]) d).val ↔ k < j := by
  let e := c.incomingHostCorner p r m hN hV (dartFlip d.val) (low_vertex_not_point c r d hD)
  let U : DD → DD := Red
  obtain ⟨j,hj₀,hjn,hJ,hELow,hAbove⟩ := c.repointedContour_firstLower p r m hN hV root hRoot d hD
  have hLeft (k : ℕ) (hk : k < j) : Cut d ((U^[k]) d).val := by
    induction k with
    | zero => exact (c.splitDualCut_selected p r m hN hV root hRoot d hD).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_contra hn
      have he := cut_exit_hits_host c p r m hN hV root hRoot d ((U^[k]) d) hD
        (ih (by omega)) hn
      have h := hAbove (k+1) hk
      have hStep : ((U^[k+1]) d) = e := by
        rw [Function.iterate_succ_apply']
        exact he
      change c.dualLow r d < (G).dist (c.dartVertex ((U^[k+1]) d).val) r at h
      rw [hStep,hELow] at h
      exact (lt_irrefl _ h)
  have hRight (k : ℕ) (hk : j+k < n) : ¬ Cut d ((U^[j+k]) d).val := by
    induction k with
    | zero =>
      intro h
      have hh := c.splitDualCut_decreasing_above_lower_endpoint p r m hN hV root hRoot d
        ((U^[j]) d) hD h
      rw [hJ,hELow] at hh
      exact (lt_irrefl _ hh)
    | succ k ih =>
      rw [Nat.add_succ,Function.iterate_succ_apply']
      intro h
      have he := cut_enter_hits_selected c p r m hN hV root hRoot d ((U^[j+k]) d)
        hD (ih (by omega)) h
      have hLoop : (U^[j+(k+1)]) d = d := by
        rw [Nat.add_succ,Function.iterate_succ_apply']
        exact he
      exact redContour_no_earlier_return c p r m hN hV root hRoot d (j+(k+1))
        (by omega) hk hLoop
  refine ⟨j,hj₀,hjn,hJ,?_⟩
  intro k hk
  constructor
  · intro h
    by_contra hn
    have hkle : j ≤ k := le_of_not_gt hn
    have hN' := hRight (k-j) (by omega)
    rw [show j+(k-j)=k by omega] at hN'
    exact hN' h
  · exact hLeft k

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
