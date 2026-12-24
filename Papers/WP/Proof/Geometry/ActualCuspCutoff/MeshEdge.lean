import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshExposure
/-! Two faces sharing an edge have opposite third vertices in the endpoint chart. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

theorem det_dot (u a b : ℂ) :
    det a u * det a b = ‖a‖ ^ 2 * ⟪u, b⟫_ℝ - ⟪u, a⟫_ℝ * ⟪b, a⟫_ℝ := by
  simp only [det, inner_eq, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem opposite {u a b c : ℂ} (ha : 1 ≤ ‖a‖) (hu : ⟪u, a⟫_ℝ = 0)
    (hp : 0 < ⟪u, b⟫_ℝ) (hn : ⟪u, c⟫_ℝ < 0) :
    ¬ (0 < det a b ↔ 0 < det a c) := by
  have ha' : 0 < ‖a‖ ^ 2 := by nlinarith
  have hb : 0 < det a u * det a b := by
    rw [det_dot, hu, zero_mul, sub_zero]
    exact mul_pos ha' hp
  have hc : det a u * det a c < 0 := by
    rw [det_dot, hu, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg ha' hn
  intro h
  rcases mul_pos_iff.mp hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hc.not_ge (mul_pos h₁ (h.mp h₂)).le
  · exact hc.not_ge (mul_nonneg_of_nonpos_of_nonpos h₁.le (not_lt.mp fun h' =>
      h₂.not_gt (h.mpr h')))

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

namespace Face

theorem third (T : N.Face w) (i j : V) :
    ∃ k, k ∈ T.set ∧ k ≠ i ∧ k ≠ j := by
  classical
  obtain ⟨k, hk, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i, j} : Finset V).card < T.set.card by
      rw [T.card]
      exact lt_of_le_of_lt Finset.card_le_two (by decide))
  exact ⟨k, hk, by simpa using hn⟩

theorem missing {T S : N.Face w} (h : T ≠ S) (hij : i ≠ j) (hi : i ∈ T.set)
    (hj : j ∈ T.set) (hi' : i ∈ S.set) (hj' : j ∈ S.set)
    (hk : k ∈ T.set) (hki : k ≠ i) (hkj : k ≠ j) : k ∉ S.set := by
  classical
  intro hk'
  have ht : ({k, i, j} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨k, i, j, hki, hkj, hij, rfl⟩
  have h₁ : ({k, i, j} : Finset V) = T.set :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hi, hj, hk])
      (by rw [ht, T.card])
  have h₂ : ({k, i, j} : Finset V) = S.set :=
    Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hi', hj', hk'])
      (by rw [ht, S.card])
  exact h (T.ext (h₁.symm.trans h₂))

theorem edge_sides (hw : Good w) (hs : N.protectedSites w)
    {T S : N.Face w} (h : T ≠ S) (hij : i ≠ j) (hi : i ∈ T.set)
    (hj : j ∈ T.set) (hi' : i ∈ S.set) (hj' : j ∈ S.set)
    (hk : k ∈ T.set) (hki : k ≠ i) (hkj : k ≠ j)
    (hl : l ∈ S.set) (hli : l ≠ i) (hlj : l ≠ j) :
    ¬ (0 < Mesh.det (N.chart (N.site i) j) (N.chart (N.site i) k) ↔
       0 < Mesh.det (N.chart (N.site i) j) (N.chart (N.site i) l)) := by
  let x := N.site i
  have hr (U : N.Face w) (hU : i ∈ U.set) : F.d x U.center ≤ 6 := by
    rw [F.comm]
    exact (U.radius hw hU).trans (by norm_num)
  obtain ⟨v, c, hv, hc⟩ := T.expose hw hs (hr T hi)
  obtain ⟨u, d, hu, hd⟩ := S.expose hw hs (hr S hi')
  have he : c = d := by
    have h₁ := (hc i).mpr hi
    have h₂ := (hd i).mpr hi'
    simp only [plane, x, F.log_self, inner_zero_right, mul_zero, sub_zero] at h₁ h₂
    exact h₁.symm.trans h₂
  subst d
  have h₁ : c < N.plane w x u k :=
    (hu k).lt_of_ne (fun he => missing h hij hi hj hi' hj' hk hki hkj ((hd k).mp he.symm))
  have h₂ : c < N.plane w x v l :=
    (hv l).lt_of_ne (fun he => missing h.symm hij hi' hj' hi hj hl hli hlj ((hc l).mp he.symm))
  have h₃ := (hc k).mpr hk
  have h₄ := (hd l).mpr hl
  have h₅ := (hc j).mpr hj
  have h₆ := (hd j).mpr hj'
  unfold plane at h₁ h₂ h₃ h₄ h₅ h₆
  refine opposite (u := v - u) (N.sep _ _ hij) ?_ ?_ ?_ <;>
    rw [inner_sub_left] <;> unfold chart <;> unfold x at * <;> linarith

theorem edge_count (hw : Good w) (hs : N.protectedSites w) (hij : i ≠ j)
    (A : Finset (N.Face w)) (h : ∀ T ∈ A, i ∈ T.set ∧ j ∈ T.set) :
    A.card ≤ 2 := by
  classical
  choose g hg hi hj using fun T : A => third T.val i j
  let b : A → Bool := fun T => decide
    (0 < Mesh.det (N.chart (N.site i) j) (N.chart (N.site i) (g T)))
  have hb : Function.Injective b := by
    intro T S he
    by_contra hn
    apply edge_sides hw hs (fun h' => hn (Subtype.ext h')) hij
      (h T.val T.property).1 (h T.val T.property).2
      (h S.val S.property).1 (h S.val S.property).2
      (hg T) (hi T) (hj T) (hg S) (hi S) (hj S)
    simpa [b] using he
  simpa using Fintype.card_le_of_injective b hb

end Face

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
