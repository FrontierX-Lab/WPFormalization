import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualCutOrder

/-! An actual decreasing corner on the away side of a selected black
edge cannot have the label of its low endpoint or any smaller label. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "R" => c.vertexRotation p
local notation "G" => c.contour.successorGraph
local notation "Contraction" => c.diagonalContractionRotation p r
local notation "Down" => c.repointedDescends r

private theorem reverseRotation_vertex (x : D) :
    c.dartVertex ((R).symm x) = c.dartVertex x := by
  have h := c.vertexRotation_preserves_vertex p ((R).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem reverseRotation_iterates_vertex (x : D) (k : ℕ) :
    c.dartVertex ((((R).symm : D → D)^[k]) x) = c.dartVertex x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',reverseRotation_vertex c p,ih]

include hN hV in
private theorem precedingHost_exists (x : D) (hx : c.dartVertex x ≠ r) :
    ∃ k, Down ((((R).symm : D → D)^[k]) x) := by
  obtain ⟨a,ha⟩ := c.repointedDescendingDart_covers r (c.dartVertex x) hx
  have h := (c.vertexRotation_sameCycle_iff_dartVertex p m hN hV x a.val).mpr ha.symm
  have h' : Equiv.Perm.SameCycle (R)⁻¹ x a.val := h.inv
  obtain ⟨k,hk⟩ := h'.exists_nat_pow_eq
  have hInv : ((R)⁻¹ : Equiv.Perm D) = (R).symm := rfl
  have he : (((R).symm : D → D)^[k]) x = a.val := by
    simpa only [Equiv.Perm.coe_pow,hInv] using hk
  exact ⟨k,he.symm ▸ a.property⟩

/-- The original backward rank from the incoming dart to its owner. -/
def incomingHostRank (x : D) (hx : c.dartVertex x ≠ r) : ℕ := by
  classical
  exact Nat.find (precedingHost_exists c p r m hN hV x hx)

theorem incomingHostRank_not_desc_before (x : D) (hx : c.dartVertex x ≠ r)
    (k : ℕ) (hk : k < c.incomingHostRank p r m hN hV x hx) :
    ¬ Down ((((R).symm : D → D)^[k]) x) := by
  classical
  exact Nat.find_min (precedingHost_exists c p r m hN hV x hx) hk

/-- The true corner which owns an incoming dart in the old cyclic
order, obtained by scanning back to the preceding decreasing dart. -/
def incomingHostCorner (x : D) (hx : c.dartVertex x ≠ r) : DD := by
  classical
  exact ⟨(((R).symm : D → D)^[c.incomingHostRank p r m hN hV x hx]) x,
    Nat.find_spec (precedingHost_exists c p r m hN hV x hx)⟩

/-- A first decreasing dart along the backward original rotation is
encountered at the exact incoming block rank. -/
theorem incomingHostRank_eq_of_first (x : D) (hx : c.dartVertex x ≠ r) (d : DD) (k : ℕ)
    (hLast : (((R).symm : D → D)^[k]) x = d.val)
    (hEarlier : ∀ j < k, ¬ Down ((((R).symm : D → D)^[j]) x)) :
    c.incomingHostRank p r m hN hV x hx = k := by
  classical
  let hEx := precedingHost_exists c p r m hN hV x hx
  have hFound : Down ((((R).symm : D → D)^[k]) x) := hLast.symm ▸ d.property
  have hLe : Nat.find hEx ≤ k := Nat.find_min' hEx hFound
  rcases lt_or_eq_of_le hLe with h | h
  · exact (hEarlier _ h (Nat.find_spec hEx)).elim
  · exact h

/-- A first decreasing dart along the backward original rotation is
the exact owner of the incoming dart. -/
theorem incomingHostCorner_eq_of_first (x : D) (hx : c.dartVertex x ≠ r) (d : DD) (k : ℕ)
    (hLast : (((R).symm : D → D)^[k]) x = d.val)
    (hEarlier : ∀ j < k, ¬ Down ((((R).symm : D → D)^[j]) x)) :
    c.incomingHostCorner p r m hN hV x hx = d := by
  have hRank := c.incomingHostRank_eq_of_first p r m hN hV x hx d k hLast hEarlier
  apply Subtype.ext
  change (((R).symm : D → D)^[c.incomingHostRank p r m hN hV x hx]) x = d.val
  rwa [hRank]

theorem incomingHostRank_eq_zero_of_down (d : DD) (hd : c.dartVertex d.val ≠ r) :
    c.incomingHostRank p r m hN hV d.val hd = 0 :=
  c.incomingHostRank_eq_of_first p r m hN hV d.val hd d 0 rfl (by simp)

theorem incomingHostCorner_eq_self_of_down (d : DD) (hd : c.dartVertex d.val ≠ r) :
    c.incomingHostCorner p r m hN hV d.val hd = d :=
  c.incomingHostCorner_eq_of_first p r m hN hV d.val hd d 0 rfl (by simp)

theorem incomingHostRank_pos_of_up (x : D) (hx : c.dartVertex x ≠ r) (hUp : ¬ Down x) :
    0 < c.incomingHostRank p r m hN hV x hx := by
  by_contra hn
  have hz : c.incomingHostRank p r m hN hV x hx = 0 := Nat.eq_zero_of_not_pos hn
  have h := (c.incomingHostCorner p r m hN hV x hx).property
  change Down ((((R).symm : D → D)^[c.incomingHostRank p r m hN hV x hx]) x) at h
  rw [hz,Function.iterate_zero_apply] at h
  exact hUp h

/-- Every increasing step within an actual vertex block advances its
rank by one and leaves the exact preceding decreasing corner fixed. -/
theorem incomingHost_rotation_up (x : D) (hx : c.dartVertex x ≠ r)
    (hx' : c.dartVertex (R x) ≠ r) (hUp : ¬ Down (R x)) :
    c.incomingHostRank p r m hN hV (R x) hx' = c.incomingHostRank p r m hN hV x hx + 1 ∧
      c.incomingHostCorner p r m hN hV (R x) hx' = c.incomingHostCorner p r m hN hV x hx := by
  let k := c.incomingHostRank p r m hN hV x hx
  let d := c.incomingHostCorner p r m hN hV x hx
  let T : D → D := (R).symm
  have hShift (j : ℕ) : (T^[j+1]) (R x) = (T^[j]) x := by
    rw [Function.iterate_succ_apply]
    exact congrArg (T^[j]) ((R).symm_apply_apply x)
  have hEnd : (T^[k+1]) (R x) = d.val := hShift k
  have hBefore (j : ℕ) (hj : j < k+1) : ¬ Down ((T^[j]) (R x)) := by
    cases j with
    | zero => exact hUp
    | succ j =>
      rw [hShift]
      exact c.incomingHostRank_not_desc_before p r m hN hV x hx j (by omega)
  exact ⟨c.incomingHostRank_eq_of_first p r m hN hV (R x) hx' d (k+1) hEnd hBefore,
    c.incomingHostCorner_eq_of_first p r m hN hV (R x) hx' d (k+1) hEnd hBefore⟩

@[simp] theorem incomingHostCorner_vertex (x : D) (hx : c.dartVertex x ≠ r) :
    c.dartVertex (c.incomingHostCorner p r m hN hV x hx).val = c.dartVertex x :=
  reverseRotation_iterates_vertex c p x _

private theorem high_eq_low_succ (d : DD) :
    (G).dist (c.dartVertex d.val) r = c.dualLow r d + 1 := d.property.symm

private theorem cut_incomingHost_below (root : DD) (hRoot : c.dartVertex (dartFlip root.val) = r)
    (d : DD) (hD : 0 < c.dualLow r d)
    (x : D) (hx : c.dartVertex x ≠ r)
    (hLow : (G).dist (c.dartVertex x) r < c.dualLow r d) :
    c.splitDualCut p r m hN hV root hRoot d (c.incomingHostCorner p r m hN hV x hx).val ↔
      c.splitDualCut p r m hN hV root hRoot d x := by
  classical
  let cut := c.splitDualCut p r m hN hV root hRoot d
  let k := c.incomingHostRank p r m hN hV x hx
  let turn : D → D := (R).symm
  have he (j : ℕ) (hj : j ≤ k) :
      cut ((turn^[j]) x) ↔ cut x := by
    induction j with
    | zero => exact Iff.rfl
    | succ j ih =>
      let a := (turn^[j]) x
      have hUp : ¬ Down a :=
        c.incomingHostRank_not_desc_before p r m hN hV x hx j (by omega)
      let b := turn a
      have hSame : c.dartVertex b = c.dartVertex x :=
        (reverseRotation_vertex c p a).trans (reverseRotation_iterates_vertex c p x j)
      have hB : Contraction b = a := by
        have hEq : R b = a := (R).apply_symm_apply a
        rw [c.diagonalContractionRotation_of_up p r b (hEq.symm ▸ hUp),hEq]
      have hNoD : b ≠ d.val := by
        intro h
        rw [←hSame,h,high_eq_low_succ c r d] at hLow
        omega
      have hNoFlip : b ≠ dartFlip d.val := by
        intro h
        rw [←hSame,h] at hLow
        exact (Nat.lt_irrefl (c.dualLow r d)) hLow
      have hCut := c.splitDualCut_contractedRotation_of_other p r m hN hV root hRoot
        d b hD hNoD hNoFlip
      rw [hB] at hCut
      rw [Function.iterate_succ_apply']
      exact hCut.symm.trans (ih (by omega))
  exact he k le_rfl

/-- Every decreasing corner on the away side has label strictly
above the selected edge's lower endpoint. Otherwise a minimum on
that side would have a strictly lower true successor on the same side. -/
theorem splitDualCut_decreasing_above_lower_endpoint (root : DD)
    (hRoot : c.dartVertex (dartFlip root.val) = r) (d q : DD)
    (hD : 0 < c.dualLow r d) (hq : c.splitDualCut p r m hN hV root hRoot d q.val) :
    c.dualLow r d < (G).dist (c.dartVertex q.val) r := by
  classical
  by_contra hqLow
  let cut := c.splitDualCut p r m hN hV root hRoot d
  let A := Finset.univ.filter (fun a : DD => cut a.val)
  let high : DD → ℕ := fun a => (G).dist (c.dartVertex a.val) r
  let heights := A.image high
  have hqa : q ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
  have hNe : heights.Nonempty := ⟨high q,Finset.mem_image.mpr ⟨q,hqa,rfl⟩⟩
  obtain ⟨a,ha,hMin⟩ := Finset.mem_image.mp (Finset.min'_mem heights hNe)
  have hAcut := (Finset.mem_filter.mp ha).2
  have hAmin : high a ≤ high q := by
    rw [hMin]
    exact Finset.min'_le heights (high q) (Finset.mem_image.mpr ⟨q,hqa,rfl⟩)
  have hANe : a ≠ d := by
    intro h
    subst a
    have hHigh := high_eq_low_succ c r d
    change (G).dist (c.dartVertex d.val) r ≤ (G).dist (c.dartVertex q.val) r at hAmin
    omega
  have hLcut := (c.splitDualCut_flip_of_other_descending p r m hN hV root hRoot
    d a hD hANe).mp hAcut
  let x := dartFlip a.val
  have hx : c.dartVertex x ≠ r := fun h =>
    c.splitDualCut_not_at_point p r m hN hV root hRoot d x hD h hLcut
  let b := c.incomingHostCorner p r m hN hV x hx
  have hvertex : c.dartVertex b.val = c.dartVertex x :=
    c.incomingHostCorner_vertex p r m hN hV x hx
  have hLlow : (G).dist (c.dartVertex x) r < c.dualLow r d := by
    change (G).dist (c.dartVertex a.val) r ≤ (G).dist (c.dartVertex q.val) r at hAmin
    change c.dualLow r a < c.dualLow r d
    have hHigh := high_eq_low_succ c r a
    omega
  have hBcut : cut b.val := (cut_incomingHost_below c p r m hN hV root hRoot
    d hD x hx hLlow).mpr hLcut
  have hB : high a ≤ high b := by
    rw [hMin]
    exact Finset.min'_le heights _ (Finset.mem_image.mpr
      ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hBcut⟩,rfl⟩)
  change (G).dist (c.dartVertex a.val) r ≤ (G).dist (c.dartVertex b.val) r at hB
  rw [hvertex] at hB
  have hHigh := high_eq_low_succ c r a
  change (G).dist (c.dartVertex a.val) r ≤ c.dualLow r a at hB
  omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
