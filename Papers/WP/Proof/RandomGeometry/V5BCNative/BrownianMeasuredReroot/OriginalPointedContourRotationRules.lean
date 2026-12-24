import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourVertexRotation

/-! Concrete application rules for the constructed vertex rotation.
The ranked entrance, adjacency and exit properties translate to actual
dart equalities under the sorted vertex-fiber permutation. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u

variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

private theorem min_fin_index {A : Type*} {m : ℕ} (e : A ≃ Fin m) (a : A)
    (ha : ∀ b, e a ≤ e b) : (e a).val = 0 := by
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt (e a).isLt⟩
  have h := ha (e.symm z)
  rw [e.apply_symm_apply] at h
  change (e a).val ≤ 0 at h
  omega

private theorem max_fin_index {A : Type*} {m : ℕ} (e : A ≃ Fin m) (a : A)
    (ha : ∀ b, e b ≤ e a) : (e a).val + 1 = m := by
  have hm := (e a).isLt
  by_contra! he
  let z : Fin m := ⟨(e a).val + 1, by omega⟩
  have h := ha (e.symm z)
  rw [e.apply_symm_apply] at h
  change (e a).val + 1 ≤ (e a).val at h
  omega

private theorem consecutive_fin_indices {A : Type*} {m : ℕ} (e : A ≃ Fin m) (a b : A)
    (hab : e a < e b) (hbetween : ∀ d, ¬ (e a < e d ∧ e d < e b)) :
    (e b).val = (e a).val + 1 := by
  change (e a).val < (e b).val at hab
  have hm := (e b).isLt
  by_contra! he
  let z : Fin m := ⟨(e a).val + 1, by omega⟩
  have h := hbetween (e.symm z)
  rw [e.apply_symm_apply] at h
  change ¬ ((e a).val < (e a).val + 1 ∧ (e a).val + 1 < (e b).val) at h
  omega

private theorem incomingIndex_le_iff (i : Fin n) (a b : {j : Fin n // c.target j = some i}) :
    c.incomingIndex i a ≤ c.incomingIndex i b ↔ incomingRank i a.val ≤ incomingRank i b.val := by
  rw [← not_lt, ← not_lt, c.incomingIndex_lt_iff]

private theorem vertexRotation_apply_via_blocks (pairing : c.OppositeCornerPairing) (v : V)
    (i j : {i : Fin n // c.vertex i = v}) (a : c.CornerDartBlock i.val) (b : c.CornerDartBlock j.val)
    (hmove : blockRotation (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      ⟨i, c.cornerBlockIndex i.val a⟩ = ⟨j, c.cornerBlockIndex j.val b⟩) :
    c.vertexRotation pairing (c.incidentDartCornerBlockEquiv v ⟨i, a⟩).val =
      (c.incidentDartCornerBlockEquiv v ⟨j, b⟩).val := by
  rw [c.vertexRotation_apply_of_fiber]
  apply congrArg Subtype.val
  apply (c.realVertexIndices v).injective
  rw [c.rotateVertexFiber_realIndices, c.realVertexIndices_apply_block, c.realVertexIndices_apply_block]
  exact hmove

/-- At an empty incoming block, the outgoing dart advances to the
outgoing dart of the next original corner at that vertex. -/
theorem vertexRotation_outgoing_of_empty (pairing : c.OppositeCornerPairing) (i : Fin n)
    (h : ∀ j, c.target j ≠ some i) :
    c.vertexRotation pairing (i, false) = (pairing.cornerTurn c i, false) := by
  let v := c.vertex i
  let a : {i : Fin n // c.vertex i = v} := ⟨i, rfl⟩
  let b := pairing.turnAtVertex c v a
  have hzero : c.incomingCount i = 0 := by
    by_contra! hp
    let j := (c.incomingIndex i).symm ⟨0, by omega⟩
    exact h j.val j.property
  have hlast : (0 : Fin (c.incomingCount a.val + 1)) = Fin.last (c.incomingCount a.val) :=
    Fin.ext hzero.symm
  have hm : blockRotation (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      ⟨a, c.cornerBlockIndex a.val (.inl ())⟩ = ⟨b, c.cornerBlockIndex b.val (.inl ())⟩ := by
    rw [c.cornerBlockIndex_outgoing, c.cornerBlockIndex_outgoing, hlast]
    exact blockRotation_apply_last _ _ _
  exact c.vertexRotation_apply_via_blocks pairing v a b (.inl ()) (.inl ()) hm

/-- A nonempty block starts by advancing from its outgoing dart to
its first incoming reverse dart. -/
theorem vertexRotation_outgoing_to_first (pairing : c.OppositeCornerPairing) (i j : Fin n)
    (ht : c.target j = some i)
    (hm : ∀ s, c.target s = some i → incomingRank i j ≤ incomingRank i s) :
    c.vertexRotation pairing (i, false) = (j, true) := by
  let v := c.vertex i
  let a : {i : Fin n // c.vertex i = v} := ⟨i, rfl⟩
  let b : {j : Fin n // c.target j = some i} := ⟨j, ht⟩
  have hzero := min_fin_index (c.incomingIndex i) b (fun s =>
    (c.incomingIndex_le_iff i b s).mpr (hm s.val s.property))
  have hp := Nat.zero_lt_of_lt (c.incomingIndex i b).isLt
  have hidx : (⟨1, Nat.succ_lt_succ hp⟩ : Fin (c.incomingCount i + 1)) =
      (c.incomingIndex i b).succ := Fin.ext (by change 1 = (c.incomingIndex i b).val + 1; omega)
  have hm : blockRotation (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      ⟨a, c.cornerBlockIndex a.val (.inl ())⟩ = ⟨a, c.cornerBlockIndex a.val (.inr b)⟩ := by
    rw [c.cornerBlockIndex_outgoing, c.cornerBlockIndex_incoming]
    have hp' : (0 : Fin (c.incomingCount a.val + 1)).val < c.incomingCount a.val := hp
    have hm := blockRotation_apply_inner (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      a 0 hp'
    exact hm.trans (congrArg (Sigma.mk a) hidx)
  exact c.vertexRotation_apply_via_blocks pairing v a a (.inl ()) (.inr b) hm

/-- Consecutive incoming reverse darts in a real block rotate to one
another. The strict comparison and absence of an intermediate rank
are tested in the exact target fiber. -/
theorem vertexRotation_incoming_to_consecutive (pairing : c.OppositeCornerPairing) (i j k : Fin n)
    (hj : c.target j = some i) (hk : c.target k = some i)
    (hlt : incomingRank i j < incomingRank i k)
    (hbetween : ∀ s, c.target s = some i → ¬ (incomingRank i j < incomingRank i s ∧
      incomingRank i s < incomingRank i k)) :
    c.vertexRotation pairing (j, true) = (k, true) := by
  let v := c.vertex i
  let a : {i : Fin n // c.vertex i = v} := ⟨i, rfl⟩
  let b : {j : Fin n // c.target j = some i} := ⟨j, hj⟩
  let d : {j : Fin n // c.target j = some i} := ⟨k, hk⟩
  have hidx := consecutive_fin_indices (c.incomingIndex i) b d
    ((c.incomingIndex_lt_iff i b d).mpr hlt) (fun s hs =>
      hbetween s.val s.property ⟨(c.incomingIndex_lt_iff i b s).mp hs.1,
        (c.incomingIndex_lt_iff i s d).mp hs.2⟩)
  have hbound : (c.incomingIndex i b).succ.val < c.incomingCount i := by
    have h := (c.incomingIndex i d).isLt
    change (c.incomingIndex i b).val + 1 < c.incomingCount i
    omega
  have hnext :
      (⟨(c.incomingIndex i b).succ.val + 1, Nat.succ_lt_succ hbound⟩ :
        Fin (c.incomingCount i + 1)) = (c.incomingIndex i d).succ :=
    Fin.ext (by change (c.incomingIndex i b).val + 1 + 1 = (c.incomingIndex i d).val + 1; omega)
  have hm : blockRotation (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      ⟨a, c.cornerBlockIndex a.val (.inr b)⟩ = ⟨a, c.cornerBlockIndex a.val (.inr d)⟩ := by
    rw [c.cornerBlockIndex_incoming, c.cornerBlockIndex_incoming]
    have hb : (c.incomingIndex a.val b).succ.val < c.incomingCount a.val := hbound
    have hm := blockRotation_apply_inner (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      a (c.incomingIndex a.val b).succ hb
    exact hm.trans (congrArg (Sigma.mk a) hnext)
  exact c.vertexRotation_apply_via_blocks pairing v a a (.inr b) (.inr d) hm

/-- The last incoming reverse dart exits its block at the outgoing
dart of the next original corner. -/
theorem vertexRotation_incoming_last_exits (pairing : c.OppositeCornerPairing) (i j : Fin n)
    (ht : c.target j = some i)
    (hmax : ∀ s, c.target s = some i → incomingRank i s ≤ incomingRank i j) :
    c.vertexRotation pairing (j, true) = (pairing.cornerTurn c i, false) := by
  let v := c.vertex i
  let a : {i : Fin n // c.vertex i = v} := ⟨i, rfl⟩
  let b := pairing.turnAtVertex c v a
  let d : {j : Fin n // c.target j = some i} := ⟨j, ht⟩
  have hidx := max_fin_index (c.incomingIndex i) d (fun s =>
    (c.incomingIndex_le_iff i s d).mpr (hmax s.val s.property))
  have hlast : (c.incomingIndex i d).succ = Fin.last (c.incomingCount i) :=
    Fin.ext hidx
  have hm : blockRotation (pairing.turnAtVertex c v) (fun k => c.incomingCount k.val)
      ⟨a, c.cornerBlockIndex a.val (.inr d)⟩ = ⟨b, c.cornerBlockIndex b.val (.inl ())⟩ := by
    rw [c.cornerBlockIndex_incoming, c.cornerBlockIndex_outgoing, hlast]
    exact blockRotation_apply_last _ _ _
  exact c.vertexRotation_apply_via_blocks pairing v a b (.inr d) (.inl ()) hm

private theorem distinguishedIndex_lt_iff (a b : c.IncidentDart none) :
    c.distinguishedIndex.symm a < c.distinguishedIndex.symm b ↔ a.val.1 < b.val.1 := by
  simp only [distinguishedIndex, Equiv.symm_trans_apply,
    OrderIso.coe_symm_toEquiv, OrderIso.lt_iff_lt] <;> rfl

private theorem distinguishedIndex_le_iff (a b : c.IncidentDart none) :
    c.distinguishedIndex.symm a ≤ c.distinguishedIndex.symm b ↔ a.val.1 ≤ b.val.1 := by
  rw [← not_lt, ← not_lt, c.distinguishedIndex_lt_iff]

private theorem distinguished_fiber_target (d : c.IncidentDart none) : c.target d.val.1 = none := by
  rcases d with ⟨⟨i, b⟩, h⟩
  cases b
  · change some (c.vertex i) = none at h
    contradiction
  · change (c.target i).map c.vertex = none at h
    cases ht : c.target i <;> simp [ht] at h ⊢

private theorem followingRank_of_lt {a b : Fin n} (h : a < b) :
    followingRank a b = (b.val : ℤ) - a.val := by
  rw [followingRank, ite_eq_right (ne_of_gt h), incomingRank]
  have ha := a.isLt
  have hb := b.isLt
  change a.val < b.val at h
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem followingRank_of_gt {a b : Fin n} (h : b < a) :
    followingRank a b = (n : ℤ) + b.val - a.val := by
  rw [followingRank, ite_eq_right (ne_of_lt h), incomingRank]
  have hs : (n : ℤ) + b.val - a.val - n = (b.val : ℤ) - a.val := by omega
  have he := Int.sub_emod_right ((n : ℤ) + b.val - a.val) n
  rw [hs] at he
  rw [he]
  have ha := a.isLt
  have hb := b.isLt
  change b.val < a.val at h
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem one_le_followingRank (a b : Fin n) : 1 ≤ followingRank a b := by
  have ha := a.isLt
  have hb := b.isLt
  rcases lt_trichotomy a b with h | rfl | h
  · rw [followingRank_of_lt h]
    change a.val < b.val at h
    omega
  · rw [followingRank, ite_eq_left rfl]
    omega
  · rw [followingRank_of_gt h]
    omega

private theorem finRotate_value {m : ℕ} (i : Fin m) :
    (finRotate m i).val = (i.val + 1) % m := by
  let _ : NeZero m := i.neZero
  have h := congrArg Fin.val (finRotate_apply i)
  rw [h, Fin.add_def]
  change (i.val + (1 : Fin m).val) % m = (i.val + 1) % m
  rw [Fin.val_one' m, Nat.add_mod_mod]

/-- Among the bottom's actual incoming darts, the least positive
cyclic rank is exactly its constructed rotation successor. The rank
includes the one-element fiber, in which rotation returns to itself. -/
theorem vertexRotation_distinguished_to_next (pairing : c.OppositeCornerPairing) (a b : Fin n)
    (ha : c.target a = none) (hb : c.target b = none)
    (hnext : ∀ s, c.target s = none → followingRank a b ≤ followingRank a s) :
    c.vertexRotation pairing (a, true) = (b, true) := by
  let e := c.distinguishedIndex
  let x : c.IncidentDart none := ⟨(a, true), by
    change (c.target a).map c.vertex = none
    rw [ha, Option.map_none]⟩
  let y : c.IncidentDart none := ⟨(b, true), by
    change (c.target b).map c.vertex = none
    rw [hb, Option.map_none]⟩
  have hrot : finRotate _ (e.symm x) = e.symm y := by
    rcases lt_or_ge a b with hab | hba
    · have hidx := consecutive_fin_indices e.symm x y
        ((c.distinguishedIndex_lt_iff x y).mpr hab) (by
          intro d hd
          have h₁ : a < d.val.1 := (c.distinguishedIndex_lt_iff x d).mp hd.1
          have h₂ : d.val.1 < b := (c.distinguishedIndex_lt_iff d y).mp hd.2
          have h := hnext d.val.1 (c.distinguished_fiber_target d)
          rw [followingRank_of_lt hab, followingRank_of_lt h₁] at h
          change d.val.1.val < b.val at h₂
          omega)
      apply Fin.ext
      rw [finRotate_value, ← hidx, Nat.mod_eq_of_lt (e.symm y).isLt]
    · have hx : ∀ d, e.symm d ≤ e.symm x := by
        intro d
        apply (c.distinguishedIndex_le_iff d x).mpr
        by_contra! hd
        have h := hnext d.val.1 (c.distinguished_fiber_target d)
        rw [followingRank_of_lt (show a < d.val.1 from hd)] at h
        have hlt := d.val.1.isLt
        rcases eq_or_lt_of_le hba with he | hlt'
        · rw [he, followingRank, ite_eq_left rfl] at h
          omega
        · rw [followingRank_of_gt hlt'] at h
          omega
      have hy : ∀ d, e.symm y ≤ e.symm d := by
        intro d
        apply (c.distinguishedIndex_le_iff y d).mpr
        by_contra! hd
        have h := hnext d.val.1 (c.distinguished_fiber_target d)
        have hda : d.val.1 < a := (show d.val.1 < b from hd).trans_le hba
        rw [followingRank_of_gt hda] at h
        rcases eq_or_lt_of_le hba with he | hlt
        · rw [he, followingRank, ite_eq_left rfl] at h
          change d.val.1.val < a.val at hda
          omega
        · rw [followingRank_of_gt hlt] at h
          change d.val.1.val < b.val at hd
          omega
      apply Fin.ext
      rw [finRotate_value, max_fin_index e.symm x hx, Nat.mod_self, min_fin_index e.symm y hy]
  have hy : c.distinguishedRotation x = y := by
    change e (finRotate _ (e.symm x)) = y
    rw [hrot, e.apply_symm_apply]
  have h := c.vertexRotation_apply_of_fiber pairing x
  change c.vertexRotation pairing (a, true) = (c.distinguishedRotation x).val at h
  rw [h, hy]

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
