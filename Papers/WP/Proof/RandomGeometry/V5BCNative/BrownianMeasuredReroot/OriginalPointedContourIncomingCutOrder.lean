import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedSuccessor

/-! The actual incoming order inside a recovered corner is read from
the dual cut. Among two edges assigned to that same corner, passing
their exact incidence changes the cut colour at the selected rank. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

private theorem reverse_pow_window {D : Type*} (R : Equiv.Perm D) (x y : D) (i k : ℕ)
    (hi : i ≤ k) (hWindow : (R.symm^k) x = y) :
    (R^i) y = (R.symm^(k-i)) x := by
  apply (R.symm^i).injective
  rw [←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←pow_add]
  have hIndex : i+(k-i)=k := by omega
  have hInv : R.symm^i * R^i = 1 := by
    change (R⁻¹)^i * R^i = 1
    rw [inv_pow,inv_mul_cancel]
  rw [hIndex,hInv,Equiv.Perm.one_apply,hWindow]

private theorem cut_at_rank {A : Type*} (visit : ℕ → A) (selected : A → Prop)
    (rank level : ℕ) (hStart : ¬ selected (visit 0))
    (hStep : ∀ i, i < level →
      (selected (visit (i+1)) ↔ selected (visit i) ∨ i = rank)) :
    selected (visit level) ↔ rank < level := by
  have hVisit (i : ℕ) (hi : i ≤ level) : selected (visit i) ↔ rank < i := by
    induction i with
    | zero => exact iff_of_false hStart (Nat.not_lt_zero _)
    | succ i ih =>
      have hNat : (rank < i ∨ i = rank) ↔ rank < i+1 := by omega
      exact (hStep i (Nat.lt_of_succ_le hi)).trans
        ((or_congr (ih (Nat.le_of_succ_le hi)) Iff.rfl).trans hNat)
  exact hVisit level le_rfl

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "R" => c.vertexRotation p
local notation "G" => c.contour.successorGraph
local notation "Down" => c.repointedDescends r
local notation "Host" => c.incomingHostCorner p r m hN hV
local notation "Rank" => c.incomingHostRank p r m hN hV

private theorem incoming_block_pow (x : D) (hx : c.dartVertex x ≠ r)
    (i : ℕ) (hi : i ≤ Rank x hx) :
    ((R)^i) (Host x hx).val = (((R).symm)^(Rank x hx-i)) x := by
  apply reverse_pow_window (R) x (Host x hx).val i _ hi
  simp only [Equiv.Perm.coe_pow]
  rfl

private theorem incoming_block_endpoint (x : D) (hx : c.dartVertex x ≠ r) :
    ((R)^(Rank x hx)) (Host x hx).val = x := by
  rw [incoming_block_pow c p r m hN hV x hx _ le_rfl,Nat.sub_self,pow_zero,Equiv.Perm.one_apply]

private theorem incoming_block_up (x : D) (hx : c.dartVertex x ≠ r) (i : ℕ)
    (hi₀ : 0 < i) (hi : i ≤ Rank x hx) :
    ¬ Down (((R)^i) (Host x hx).val) := by
  rw [incoming_block_pow c p r m hN hV x hx i hi,Equiv.Perm.coe_pow]
  exact c.incomingHostRank_not_desc_before p r m hN hV x hx _ (by omega)

private theorem incoming_block_vertex (x : D) (hx : c.dartVertex x ≠ r) (i : ℕ) :
    c.dartVertex (((R)^i) (Host x hx).val) = c.dartVertex x := by
  induction i with
  | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using
      c.incomingHostCorner_vertex p r m hN hV x hx
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,c.vertexRotation_preserves_vertex,ih]

private theorem incoming_block_rank_of_visit (x : D) (hx : c.dartVertex x ≠ r)
    (i : ℕ) (hi : i ≤ Rank x hx) (y : D) (hy : c.dartVertex y ≠ r)
    (hVisit : ((R)^i) (Host x hx).val = y) : Rank y hy = i := by
  have hReverse (l : ℕ) (hl : l ≤ i) :
      ((((R).symm : D → D)^[l]) y) = ((R)^(i-l)) (Host x hx).val := by
    have h := reverse_pow_window (R).symm (Host x hx).val y l i hl
      (by simpa only [Equiv.symm_symm] using hVisit)
    simpa only [Equiv.symm_symm,Equiv.Perm.coe_pow] using h
  apply c.incomingHostRank_eq_of_first p r m hN hV y hy (Host x hx) i
  · rw [hReverse i le_rfl,Nat.sub_self,pow_zero,Equiv.Perm.one_apply]
  · intro l hl
    rw [hReverse l hl.le]
    exact incoming_block_up c p r m hN hV x hx (i-l) (by omega) (by omega)

/-- The last dart of an actual vertex block advances to the next
decreasing corner. No other dart in the same block has a greater rank. -/
theorem incoming_block_final_rotation (x : D) (hx : c.dartVertex x ≠ r) (hNext : Down (R x)) :
    c.repointedVertexRotation p r (Host x hx) = ⟨R x,hNext⟩ ∧
      ∀ y : D, ∀ hy : c.dartVertex y ≠ r, Host y hy = Host x hx → Rank y hy ≤ Rank x hx := by
  classical
  have hLast : ((R)^(Rank x hx+1)) (Host x hx).val = R x := by
    rw [pow_succ',Equiv.Perm.mul_apply,incoming_block_endpoint c p r m hN hV x hx]
  constructor
  · exact firstReturnPerm_eq_of_first (R) (Down) (Host x hx) ⟨R x,hNext⟩
      (Rank x hx+1) (Nat.succ_pos _) hLast
      (fun j hj hj' => incoming_block_up c p r m hN hV x hx j hj (by omega))
  · intro y hy hHost
    by_contra hn
    have ha := incoming_block_up c p r m hN hV y hy (Rank x hx+1) (Nat.succ_pos _) (by omega)
    rw [hHost,hLast] at ha
    exact ha hNext

local notation "Contraction" => c.diagonalContractionRotation p r

private theorem contracted_cut_iff_crossing (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r)
    (d : DD) (hD : 0 < c.dualLow r d) (b : D)
    (hNotDown : b ≠ d.val) :
    c.splitDualCut p r m hN hV root hRoot d (Contraction b) ↔
      c.splitDualCut p r m hN hV root hRoot d b ∨ b = dartFlip d.val := by
  classical
  let cut : D → Prop := c.splitDualCut p r m hN hV root hRoot d
  change cut (Contraction b) ↔ cut b ∨ b = dartFlip d.val
  by_cases hb : b = dartFlip d.val
  · have hFlip : dartFlip b = d.val := by
      rw [hb]
      exact (dartFlip : Equiv.Perm D).left_inv d.val
    have hSelected : cut d.val := (c.splitDualCut_selected p r m hN hV root hRoot d hD).1
    have hAtFlip : cut (dartFlip b) := by rw [hFlip]; exact hSelected
    have hAtRotation : cut (Contraction b) :=
      (c.splitDualCut_contractedRotation_iff_flip p r m hN hV root hRoot d b).mpr hAtFlip
    exact iff_of_true hAtRotation (Or.inr hb)
  · exact (c.splitDualCut_contractedRotation_of_other p r m hN hV root hRoot d b hD hNotDown hb).trans
      (or_iff_left hb).symm

private theorem incoming_block_not_down_dart (d : DD) (b : D)
    (hVertex : c.dartVertex b = c.dartVertex (dartFlip d.val)) : b ≠ d.val := by
  intro h
  have hv : c.dartVertex d.val = c.dartVertex (dartFlip d.val) :=
    (congrArg c.dartVertex h).symm.trans hVertex
  have hh : (G).dist (c.dartVertex (dartFlip d.val)) r + 1 = (G).dist (c.dartVertex d.val) r := d.property
  rw [hv] at hh
  exact (ne_of_gt (Nat.lt_succ_self _)) hh

private theorem incoming_block_visit_selected (d : DD) (hd : c.dartVertex (dartFlip d.val) ≠ r)
    (x : D) (hx : c.dartVertex x ≠ r) (hHost : Host (dartFlip d.val) hd = Host x hx)
    (i : ℕ) (hi : i ≤ Rank x hx) :
    ((R)^i) (Host x hx).val = dartFlip d.val ↔ i = Rank (dartFlip d.val) hd := by
  constructor
  · intro h
    exact (incoming_block_rank_of_visit c p r m hN hV x hx i hi (dartFlip d.val) hd h).symm
  · intro h
    calc
      _ = ((R)^i) (Host (dartFlip d.val) hd).val :=
        congrArg (fun q : DD => ((R)^i) q.val) hHost.symm
      _ = ((R)^(Rank (dartFlip d.val) hd)) (Host (dartFlip d.val) hd).val :=
        congrArg (fun k : ℕ => ((R)^k) (Host (dartFlip d.val) hd).val) h
      _ = _ := incoming_block_endpoint c p r m hN hV (dartFlip d.val) hd

private theorem incoming_block_cut_step (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r)
    (d : DD) (hD : 0 < c.dualLow r d)
    (hd : c.dartVertex (dartFlip d.val) ≠ r) (x : D) (hx : c.dartVertex x ≠ r)
    (hHost : Host (dartFlip d.val) hd = Host x hx) (i : ℕ) (hi : i+1 ≤ Rank x hx) :
    c.splitDualCut p r m hN hV root hRoot d (((R)^(i+1)) (Host x hx).val) ↔
      c.splitDualCut p r m hN hV root hRoot d (((R)^i) (Host x hx).val) ∨
        i = Rank (dartFlip d.val) hd := by
  let cut : D → Prop := c.splitDualCut p r m hN hV root hRoot d
  let b : D := ((R)^i) (Host x hx).val
  have hPower : ((R)^(i+1)) (Host x hx).val = R b := by
    rw [pow_succ',Equiv.Perm.mul_apply]
  have hUp : ¬ Down (R b) := by
    rw [← hPower]
    exact incoming_block_up c p r m hN hV x hx (i+1) (Nat.succ_pos i) hi
  have hNext : Contraction b = R b := c.diagonalContractionRotation_of_up p r b hUp
  have hVertex : c.dartVertex b = c.dartVertex (dartFlip d.val) :=
    (congrArg (fun q : DD => c.dartVertex (((R)^i) q.val)) hHost.symm).trans
      (incoming_block_vertex c p r m hN hV (dartFlip d.val) hd i)
  have hNotD : b ≠ d.val := incoming_block_not_down_dart c r d b hVertex
  have hCross : cut (Contraction b) ↔ cut b ∨ b = dartFlip d.val :=
    contracted_cut_iff_crossing c p r m hN hV root hRoot d hD b hNotD
  have hVisit : b = dartFlip d.val ↔ i = Rank (dartFlip d.val) hd :=
    incoming_block_visit_selected c p r m hN hV d hd x hx hHost i (Nat.le_of_succ_le hi)
  change cut (((R)^(i+1)) (Host x hx).val) ↔ cut b ∨ i = Rank (dartFlip d.val) hd
  rw [hPower, ← hNext]
  exact hCross.trans (or_congr Iff.rfl hVisit)

/-- At a shared real incoming corner, the actual cyclic positions
of the two upward incidences are determined by the selected dual cut. -/
theorem incoming_block_rank_lt_iff_cut (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r)
    (d e : DD)
    (hD : 0 < c.dualLow r d) (hd : c.dartVertex (dartFlip d.val) ≠ r)
    (he : c.dartVertex (dartFlip e.val) ≠ r)
    (hHost : Host (dartFlip d.val) hd = Host (dartFlip e.val) he) :
    Rank (dartFlip d.val) hd < Rank (dartFlip e.val) he ↔
      c.splitDualCut p r m hN hV root hRoot d (dartFlip e.val) := by
  let cut : D → Prop := c.splitDualCut p r m hN hV root hRoot d
  change Rank (dartFlip d.val) hd < Rank (dartFlip e.val) he ↔ cut (dartFlip e.val)
  have hNoHost : ¬ cut (Host (dartFlip e.val) he).val := by
    intro h
    have hStrict := c.splitDualCut_decreasing_above_lower_endpoint p r m hN hV root hRoot
      d (Host (dartFlip e.val) he) hD h
    have hVertex : c.dartVertex (Host (dartFlip e.val) he).val = c.dartVertex (dartFlip d.val) :=
      (congrArg (fun q : DD => c.dartVertex q.val) hHost.symm).trans
        (c.incomingHostCorner_vertex p r m hN hV (dartFlip d.val) hd)
    rw [hVertex] at hStrict
    exact (Nat.lt_irrefl (c.dualLow r d)) hStrict
  let visit (i : ℕ) : D := ((R)^i) (Host (dartFlip e.val) he).val
  have hStart : ¬ cut (visit 0) := by simpa only [visit,pow_zero,Equiv.Perm.one_apply] using hNoHost
  have hStep (i : ℕ) (hi : i < Rank (dartFlip e.val) he) :
      cut (visit (i+1)) ↔ cut (visit i) ∨ i = Rank (dartFlip d.val) hd :=
    incoming_block_cut_step c p r m hN hV root hRoot d hD hd (dartFlip e.val) he hHost i
      (Nat.succ_le_of_lt hi)
  have hLast : visit (Rank (dartFlip e.val) he) = dartFlip e.val :=
    incoming_block_endpoint c p r m hN hV (dartFlip e.val) he
  have h := cut_at_rank visit cut (Rank (dartFlip d.val) hd) (Rank (dartFlip e.val) he) hStart hStep
  rw [hLast] at h
  exact h.symm

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
