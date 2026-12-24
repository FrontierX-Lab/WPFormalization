import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellAvoid

/-! Iterate the conditional bound over a deterministic sequence of
heights. A failure at every height is exponentially rare on either
the first or the last ancestral line. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

variable {x y z : ℤ} {right : Bool} {p q : Frames}

theorem plug_append (p q : Frames) (t : Forest) : plug (p ++ q) t = plug p (plug q t) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [List.cons_append, plug, ih, plug]

theorem valid.append (hp : valid right y x p) (hq : valid right z y q) :
    valid right z x (p ++ q) := by
  induction p generalizing x with
  | nil =>
    rw [valid] at hp
    rwa [List.nil_append, hp]
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [valid] at hp
    exact ⟨hq.lower.trans_lt hp.1, hp.2.1, ih hp.2.2⟩

def misses (right : Bool) (Y : ℕ → ℤ) (G : ℕ → Forest → Prop) (k : ℕ) (x : ℤ)
    (t : Forest) : Prop :=
  hit x t ∧ ∀ i < k, ∀ p u, valid right (Y (i + 1)) x p → hit (Y (i + 1)) u →
    plug p u = t → ¬G i u

variable {Y : ℕ → ℤ} {G : ℕ → Forest → Prop} {k : ℕ} {t : Forest}

theorem misses.lift (ht : misses right Y G k x t) (hy : 0 ≤ y) (hx : y ≤ x) :
    extension right y x (misses right Y G k y) t := by
  obtain ⟨p, u, hp, hu, he⟩ := decompose right hy hx ht.1
  refine ⟨p, u, hp, ⟨hu, ?_⟩, he⟩
  intro i hi q v hq hv h
  exact ht.2 i hi (p ++ q) v (hp.append hq) hv (by rw [plug_append, h, he])

theorem misses.reject (ht : misses right Y G (k + 1) (Y (k + 1)) t)
    (hy : 0 ≤ Y k) (hx : Y k ≤ Y (k + 1)) :
    reject right (Y k) (Y (k + 1)) (misses right Y G k (Y k)) (G k) t := by
  have hh : misses right Y G k (Y (k + 1)) t :=
    ⟨ht.1, fun i hi => ht.2 i (Nat.lt_succ_of_lt hi)⟩
  exact ⟨hh.lift hy hx, ht.2 k (Nat.lt_succ_self _) [] t rfl ht.1 rfl⟩

theorem barrierBound.mono {P Q : Forest → Prop} {a : ℝ}
    (hp : barrierBound P x a) (h : ∀ t, Q t → P t) : barrierBound Q x a :=
  ⟨fun t ht => hp.1 t (h _ ht), (amount_mono h).trans hp.2.1, fun H hH =>
    (amount_mono (fun t (ht : outside Q x H t) =>
      show outside P x H t from ⟨h _ ht.1, ht.2⟩)).trans (hp.2.2 _ hH)⟩

theorem misses_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hy : ∀ i, 0 < Y i) (hx : ∀ i, 32 * Y i ≤ Y (i + 1))
    (hc : ∀ i < k, chance right (Y i) (Y (i + 1)) (G i) b) :
    barrierBound (misses right Y G k (Y k)) (Y k) ((1 - b / 2) ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (initial_bound (hy 0)).mono (fun _ h => h.1)
  | succ k ih =>
    have h := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have h₀ := hy k
    have h₁ := hx k
    have ha : 0 ≤ 1 - b / 2 := by linarith
    rw [pow_succ]
    refine (reject_bound h₀ h₁ h (pow_nonneg ha k) hb hb' (hc k (Nat.lt_succ_self k))).mono ?_
    exact fun _ ht => ht.reject h₀.le (by omega)

theorem missing_mass {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hy : ∀ i, 0 < Y i) (hx : ∀ i, 32 * Y i ≤ Y (i + 1)) (hx' : Y k ≤ x)
    (hc : ∀ i < k, chance right (Y i) (Y (i + 1)) (G i) b) :
    amount (misses right Y G k x) ≤ (1 - b / 2) ^ k * hitMass x := by
  have hh := misses_bound hb hb' hy hx hc
  exact (amount_mono (fun _ ht => misses.lift ht (hy k).le hx')).trans
    (lift_bound right (hy k).le hx' hh.1 hh.2.1)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
