import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSweepGeometry

/-! Splice the descending arc into the mesh, retaining both endpoints. -/

noncomputable section
set_option autoImplicit false
open Finset
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry

variable {A : Type*} (G : Geometry A)
variable {n i : ℕ} {a : ℝ} {x : ℕ → A}

theorem splice (ha : 0 < a) (h : G.Steps n a x) (hc : G.Contact n a x i) :
    ∃ k : ℕ, i < k ∧ k < n ∧ ∃ v : ℕ → A, G.Steps n a v ∧
      (∀ j, j ≤ i + 1 ∨ k + 1 < j → v j = x j) ∧
      (∀ j, i < j → j ≤ k → G.D (v j) (v (j + 1)) ≤ a) ∧
      G.z (v (k + 1)) < G.z (v k) := by
  obtain ⟨k, hk, hn, r, y, hr, _, _, h₁, hz, hd⟩ := hc
  obtain ⟨f, hf, h₂, h₃⟩ := G.divide ha.le hr _ _ _ hz hd
  let v (j : ℕ) := if i + 1 ≤ j ∧ j ≤ k + 1 then f (j - (i + 1)) else x j
  have ho (j : ℕ) (hj : j ≤ i + 1 ∨ k + 1 < j) : v j = x j := by
    by_cases h' : j = i + 1
    · subst j
      simp [v, hk.le, hf]
    · exact ite_eq_right (by omega)
  have hi (j : ℕ) (hj : i < j) (hj' : j ≤ k) :
      G.D (v j) (v (j + 1)) ≤ a ∧ G.z (v j) - G.z (v (j + 1)) = a := by
    unfold v
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show j + 1 - (i + 1) = j - (i + 1) + 1 by omega]
    exact h₃ _ (by omega)
  refine ⟨k, hk, hn, v, ?_, ho, fun j hj hj' => (hi j hj hj').1, ?_⟩
  · intro j hj
    by_cases h' : j ≤ i ∨ k + 1 < j
    · rw [ho _ (by omega), ho _ (by omega)]
      exact h j hj
    by_cases h'' : j ≤ k
    · exact (G.upper _ _).trans (hi j (by omega) h'').1
    obtain rfl : j = k + 1 := by omega
    rw [ho (k + 1 + 1) (by omega)]
    have he : v (k + 1) = f (k - i) := by simp [v, hk.le]
    rw [he]
    exact (G.tri _ y _).trans (by linarith only [(G.upper _ _).trans h₂, h₁])
  · exact sub_pos.mp (by rw [(hi k hk le_rfl).2]; exact ha)

theorem contact_advance {X : Type*} {F : X → Finset ℕ} (p : X → ℕ → A)
    (hF : ∀ y e, e ∈ F y ↔ e ≤ n ∧ a < G.D (p y e) (p y (e + 1)))
    (ha : 0 < a) {u : X} (h : G.Steps n a (p u))
    (lift : ∀ v, G.Steps n a v → v 0 = p u 0 → v (n + 1) = p u (n + 1) →
      ∃ y, ∀ j ≤ n + 1, p y j = v j)
    (hc : G.Contact n a (p u) i) :
    Advance n F (fun y k => G.z (p y (k + 1)) < G.z (p y k)) u i := by
  obtain ⟨k, hk, hn, v, hv, ho, hi, hz⟩ := G.splice ha h hc
  obtain ⟨y, hy⟩ := lift v hv (ho _ (by omega)) (ho _ (by omega))
  refine ⟨k, y, hk, hn.le, fun _ => ?_, ?_⟩
  · dsimp only
    rw [hy _ (by omega), hy _ (by omega)]
    exact hz
  intro e he
  obtain ⟨he, ht⟩ := (hF y e).mp he
  rw [hy _ (by omega), hy _ (by omega)] at ht
  by_cases he' : e = k + 1
  · exact Or.inl he'
  by_cases hmid : i < e ∧ e ≤ k
  · exact False.elim (not_lt.mpr (hi e hmid.1 hmid.2) ht)
  rw [ho _ (by omega), ho _ (by omega)] at ht
  exact Or.inr ⟨(hF _ _).mpr ⟨he, ht⟩, by omega⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison.Sweep.Geometry
