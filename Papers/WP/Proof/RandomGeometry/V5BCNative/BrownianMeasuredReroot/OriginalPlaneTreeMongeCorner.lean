import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeRotation

/-! The face on the uncut side is independent of the corner at a clear vertex. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem constant_until (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)
    (hn : n = 2 * m) (hv : Nat.card V = m + 1) (F : Fin n → ℝ) (i j : Fin n)
    (hi : c.vertex i = c.vertex j)
    (hs : ∀ k, c.vertex k = c.vertex j → k ≠ j → F k = F (p.cornerTurn c k)) :
    F i = F j := by
  have he := (c.cornerTurn_sameCycle_iff_vertex p m hn hv i j).mpr hi
  obtain ⟨r, hr⟩ := he.exists_nat_pow_eq
  clear he
  induction r generalizing i with
  | zero =>
    rw [pow_zero] at hr
    exact congrArg F hr
  | succ r ih =>
    by_cases ht : i = j
    · exact congrArg F ht
    rw [hs i hi ht]
    apply ih
    · exact (p.cornerTurn_vertex c i).trans hi
    · rw [pow_succ] at hr
      exact hr

def Clear (c : FiniteLabelledContour V n) (f : Dart n → ℝ) (v : Option V) : Prop :=
  (∀ i, vertex c i = v → f (i, false) ≠ 0 → first c i) ∧
    ∀ i j, vertex c i = v → c.target j = some i → f (j, false) ≠ 0 →
      first c j ∨ i < j

theorem Clear.empty (h : Clear c f (vertex c i)) (hi : ¬first c i) :
    f (i, false) = 0 ∧ ∀ j, c.target j = some i → f (j, false) = 0 := by
  refine ⟨_root_.Classical.byContradiction fun he => hi (h.1 _ rfl he), ?_⟩
  intro j hj
  by_contra hc
  apply hi
  rcases h.2 i j rfl hj hc with hs | ht
  · exact (target_first hs hj).2
  · exact target_first_wrap hj ht

theorem Potential.corner (h : Potential c p f y) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hi : Clear c f (vertex c i)) (hj : c.vertex i = c.vertex j) :
    y (i, false) = y (j, false) := by
  obtain ⟨k, hk, he⟩ :
      ∃ k, c.vertex k = c.vertex i ∧ ∀ l, c.vertex l = c.vertex i → first c l → l = k := by
    by_cases hx : ∃ k, c.vertex k = c.vertex i ∧ first c k
    · obtain ⟨k, hk, hx⟩ := hx
      exact ⟨k, hk, fun l hl hs => first_unique hs hx (congrArg c.label (hl.trans hk.symm))⟩
    exact ⟨i, rfl, fun l hl hs => (hx ⟨l, hl, hs⟩).elim⟩
  have hu (a : Fin n) (ha : c.vertex a = c.vertex i) : y (a, false) = y (k, false) := by
    refine constant_until c p hn hv (fun t => y (t, false)) a k (ha.trans hk.symm) ?_
    intro l hl hl'
    have hl₁ := hl.trans hk
    have hl₂ : vertex c i = vertex c l := congrArg some hl₁.symm
    have hx := (hl₂ ▸ hi : Clear c f (vertex c l)).empty (fun hs => hl' (he _ hl₁ hs))
    exact h.empty hx.1 hx.2
  exact (hu _ rfl).trans (hu _ hj.symm).symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
