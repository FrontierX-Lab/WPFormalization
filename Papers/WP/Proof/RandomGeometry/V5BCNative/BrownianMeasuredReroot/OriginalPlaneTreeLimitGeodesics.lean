import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientChains

/-! The limiting metric has a split at each prescribed intermediate
distance, and meshes of every finite order with no distance error. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

private abbrev Distances := C(I × I, ℝ)
private abbrev Path := C(I, ℝ)
private abbrev Triple := (Path × Path) × Distances

private theorem graph_split {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (s t : I)
    (a : ℝ) (ha : 0 ≤ a) (h : a ≤ slotDistance hm q s t) :
    ∃ u : I, slotDistance hm q s u ≤ a + 2 * scale m ∧
      slotDistance hm q u t ≤ slotDistance hm q s t - a + 3 * scale m := by
  let c := originalPlaneLabelledTreeContour hm q
  let G := c.contour.successorGraph
  let x := some (vertex hm q s)
  let y := some (vertex hm q t)
  let k := ⌊a / scale m⌋₊
  have hp := scale_pos m
  have hk₁ : (k : ℝ) ≤ a / scale m := Nat.floor_le (div_nonneg ha hp.le)
  have hk₂ : a / scale m < k + (1 : ℝ) := Nat.lt_floor_add_one _
  rw [le_div_iff₀' hp] at hk₁
  rw [div_lt_iff₀' hp] at hk₂
  change a ≤ scale m * (G.dist x y : ℝ) at h
  have hk : k ≤ G.dist x y := Nat.cast_le.mp
    (le_of_mul_le_mul_left (hk₁.trans h) hp)
  obtain ⟨w, hw⟩ := c.repointed_successorGraph_connected.exists_walk_length_eq_dist x y
  let z := w.getVert k
  have h₁ : G.dist x z ≤ k := by
    exact (G.dist_le (w.take k)).trans (by rw [SimpleGraph.Walk.take_length]; exact inf_le_left)
  have h₂ : G.dist z y ≤ G.dist x y - k := by
    exact (G.dist_le (w.drop k)).trans_eq (by rw [SimpleGraph.Walk.drop_length, hw])
  obtain ⟨u, hu⟩ := represents_exists hm q z
  have hu₁ := (abs_le.mp (representative_bound hm q s u x z rfl hu)).2
  have hu₂ := (abs_le.mp (representative_bound hm q u t z y hu rfl)).2
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₁) hp.le
  have h₄ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₂) hp.le
  rw [Nat.cast_sub hk] at h₄
  change slotDistance hm q s u - scale m * G.dist x z ≤ _ at hu₁
  change slotDistance hm q u t - scale m * G.dist z y ≤ _ at hu₂
  refine ⟨u, by linarith only [hu₁, h₃, hk₁], ?_⟩
  change _ ≤ scale m * G.dist x y - _ + _
  linarith only [hu₂, h₄, hk₂]

def Splits (d : Distances) : Prop :=
  ∀ s t : I, ∀ a : ℝ, 0 ≤ a → a ≤ d (s, t) →
    ∃ u : I, d (s, u) = a ∧ d (u, t) = d (s, t) - a

theorem limit_splits {m : ℕ → ℕ} {hm : ∀ n, 0 < m n} {q : ∀ n, PlaneLabelledTree (m n)}
    {d : Distances} (htop : Tendsto m atTop atTop)
    (h : TendstoUniformly (fun n (p : I × I) => slotDistance (hm n) (q n) p.1 p.2) d atTop) :
    Splits d := by
  intro s t a ha ht
  rcases ht.eq_or_lt with rfl | ht'
  · exact ⟨t, rfl, by rw [limit_self h, sub_self]⟩
  let f (u : I) := max (d (s, u) - a) (d (u, t) - (d (s, t) - a))
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  have h₀ : f u ≤ 0 := by
    by_contra! hpos
    let δ := f u / 6
    have hp : 0 < δ := by unfold δ; positivity
    have h₁ := (h.tendsto_at (s, t)).eventually (lt_mem_nhds ht')
    have h₂ := (markScale_tendsto.comp htop).eventually (gt_mem_nhds hp)
    obtain ⟨n, ⟨hs, hδ⟩, hd⟩ := ((h₁.and h₂).and (Metric.tendstoUniformly_iff.mp h δ hp)).exists
    obtain ⟨v, hv₁, hv₂⟩ := graph_split (hm n) (q n) s t a ha hs.le
    have hgap (x y : I) : |d (x, y) - slotDistance (hm n) (q n) x y| < δ := hd (x, y)
    have h₃ := (abs_lt.mp (hgap s v)).2
    have h₄ := (abs_lt.mp (hgap v t)).2
    have h₅ := (abs_lt.mp (hgap s t)).1
    have h' : f u ≤ f v := hu (mem_univ v)
    change scale (m n) < δ at hδ
    unfold δ at hδ h₃ h₄ h₅
    refine (not_lt_of_ge h') (max_lt ?_ ?_)
    · linarith only [hv₁, h₃, hδ, hpos]
    · linarith only [hv₂, h₄, h₅, hδ, hpos]
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h₀
  have h₃ := limit_triangle h s u t
  exact ⟨u, by linarith, by linarith⟩

theorem Splits.mesh {d : Distances} (h : Splits d) (s t : I) (n : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hd : d (s, t) = ((n : ℝ) + 1) * a) :
    ∃ x : ℕ → I, x 0 = s ∧ x (n + 1) = t ∧ ∀ i ≤ n, d (x i, x (i + 1)) = a := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun i => if i = 0 then s else t, rfl, rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using hd
  | succ n ih =>
    rw [Nat.cast_succ] at hd
    have h' : a ≤ d (s, t) := by
      rw [hd]
      exact le_mul_of_one_le_left ha (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨u, hu, hu'⟩ := h s t a ha h'
    obtain ⟨x, h₀, ht, he⟩ := ih u (by rw [hu', hd]; ring)
    refine ⟨fun i => Nat.casesOn i s x, rfl, ht, ?_⟩
    rintro (_ | i) hi
    · change d (s, x 0) = a
      rwa [h₀]
    · exact he i (Nat.le_of_succ_le_succ hi)

theorem ae_geodesic_mesh {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, ∀ s t : I, ∀ n : ℕ, ∃ (x : ℕ → I) (a : ℝ),
      x 0 = s ∧ x (n + 1) = t ∧ 0 ≤ a ∧ ((n : ℝ) + 1) * a = w.2 (s, t) ∧
      ∀ i ≤ n, w.2 (x i, x (i + 1)) = a := by
  filter_upwards [ae_approximating_triples hφ hμ] with p hp
  obtain ⟨m, q, hm, ht⟩ := hp
  have htop := (tendsto_add_atTop_nat 1).comp hm
  have hd := tendstoUniformly_slotDistance (q := q) (hm := fun n => Nat.succ_pos (m n))
    htop ht.snd_nhds
  intro s t n
  let a := p.2 (s, t) / ((n : ℝ) + 1)
  have ha : 0 ≤ a := div_nonneg (limit_nonneg hd _ _) (by positivity)
  have he : ((n : ℝ) + 1) * a = p.2 (s, t) := mul_div_cancel₀ _ (by positivity)
  obtain ⟨x, hx, hy, hz⟩ := (limit_splits htop hd).mesh s t n ha he.symm
  exact ⟨x, a, hx, hy, ha, he, hz⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
