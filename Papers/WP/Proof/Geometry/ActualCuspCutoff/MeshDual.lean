import Mathlib
/-! The exposed sites at a farthest maximizing point of a polyhedral concave function. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

open Filter _root_.Topology

variable {V : Type*}

/-- A dual maximum with a secondary norm tie-break. -/
structure Peak (a : V → ℝ) (p : V → ℂ) (v : ℂ) (c : ℝ) : Prop where
  inside : ‖v‖ < 2
  lower : ∀ i, c ≤ a i - 2 * ⟪v, p i⟫_ℝ
  upper : ∀ u : ℂ, ‖u‖ ≤ 2 → ∃ i, a i - 2 * ⟪u, p i⟫_ℝ ≤ c
  outer : ∀ u : ℂ, ‖u‖ ≤ 2 → (∀ i, c ≤ a i - 2 * ⟪u, p i⟫_ℝ) → ‖u‖ ≤ ‖v‖

namespace Peak

variable [Finite V] {a : V → ℝ} {p : V → ℂ} {v : ℂ} {c : ℝ}

theorem exists_peak (a : V → ℝ) (p : V → ℂ) (hz : ∀ i, -1 ≤ a i)
    (hb : ∀ u : ℂ, ‖u‖ = 2 → ∃ i, a i - 2 * ⟪u, p i⟫_ℝ < -1) :
    ∃ v c, Peak a p v c := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨i, _⟩ := hb 2 (by norm_num)
  let : Nonempty V := ⟨i⟩
  let f := fun (j : V) (u : ℂ) => a j - 2 * ⟪u, p j⟫_ℝ
  let g := Finset.univ.inf' Finset.univ_nonempty f
  have hg : Continuous g := Continuous.finset_inf' _ (fun j _ => by unfold f; fun_prop)
  have gl (u : ℂ) (j : V) : g u ≤ f j u :=
    (Finset.inf'_le f (Finset.mem_univ j)) u
  have gu (u : ℂ) {s : ℝ} (h : ∀ j, s ≤ f j u) : s ≤ g u := by
    unfold g
    rw [Finset.inf'_apply]
    exact Finset.le_inf' _ _ (fun j _ => h j)
  have hm := isCompact_closedBall (0 : ℂ) 2
  have h₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  obtain ⟨w, hw, hmax⟩ := hm.exists_isMaxOn ⟨0, h₀⟩ hg.continuousOn
  have hle : -1 ≤ g w := (gu 0 (s := -1) (by simpa [f] using hz)).trans (hmax h₀)
  obtain ⟨v, ⟨hv, hv'⟩, hnorm⟩ :=
    (hm.inter_right (isClosed_le (continuous_const (y := g w)) hg)).exists_isMaxOn
      ⟨w, hw, show g w ≤ g w from le_rfl⟩ continuous_norm.continuousOn
  have hgv : g w ≤ g v := hv'
  refine ⟨v, g w, ?_, fun j => hgv.trans (gl v j), ?_, ?_⟩
  · refine lt_of_le_of_ne (by simpa using hv) ?_
    intro he
    obtain ⟨j, hj⟩ := hb v he
    exact hj.not_ge (hle.trans (hgv.trans (gl v j)))
  · intro u hu
    have hu' : g u ≤ g w := hmax (by simpa using hu : u ∈ closedBall (0 : ℂ) 2)
    unfold g at hu'
    rw [Finset.inf'_apply] at hu'
    obtain ⟨j, _, he⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := V))
      (fun k => f k u)
    rw [he] at hu'
    exact ⟨j, hu'⟩
  · intro u hu h
    exact hnorm (show u ∈ closedBall (0 : ℂ) 2 ∩ {y | g w ≤ g y} from
      ⟨by simpa using hu, gu u h⟩)

def active (a : V → ℝ) (p : V → ℂ) (v : ℂ) (c : ℝ) (i : V) : Prop :=
  a i - 2 * ⟪v, p i⟫_ℝ = c

theorem perturb (h : Peak a p v c) (d : ℂ) :
    ∃ t : ℝ, 0 < t ∧ ‖v + t • d‖ ≤ 2 ∧
      ∀ i, ¬ active a p v c i → c < a i - 2 * ⟪v + t • d, p i⟫_ℝ := by
  have hv : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖v + t • d‖ < 2 :=
    (show Continuous (fun t : ℝ => ‖v + t • d‖) by
      fun_prop).continuousAt.tendsto.eventually_lt_const
      (by simpa using h.inside)
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, ¬ active a p v c i →
      c < a i - 2 * ⟪v + t • d, p i⟫_ℝ := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : active a p v c i
    · exact Eventually.of_forall fun _ h' => (h' hi).elim
    have h' : c < a i - 2 * ⟪v, p i⟫_ℝ := (h.lower i).lt_of_ne (Ne.symm hi)
    have ht : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), c < a i - 2 * ⟪v + t • d, p i⟫_ℝ :=
      (show Continuous (fun t : ℝ => a i - 2 * ⟪v + t • d, p i⟫_ℝ) by
        fun_prop).continuousAt.tendsto.eventually_const_lt (by simpa using h')
    exact ht.mono fun _ ht' _ => ht'
  obtain ⟨t, hgt, h₁, h₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hv.and he).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  exact ⟨t, hgt, h₁.le, h₂⟩

theorem direction (h : Peak a p v c) (d : ℂ) :
    ∃ i, active a p v c i ∧ 0 ≤ ⟪d, p i⟫_ℝ := by
  obtain ⟨t, ht, htv, hh⟩ := h.perturb d
  obtain ⟨i, hi⟩ := h.upper _ htv
  have he : active a p v c i := Classical.byContradiction fun hn => hi.not_gt (hh i hn)
  refine ⟨i, he, ?_⟩
  unfold active at he
  rw [inner_add_left, real_inner_smul_left] at hi
  exact nonneg_of_mul_nonneg_right (show 0 ≤ t * ⟪d, p i⟫_ℝ by linarith) ht

theorem radial (h : Peak a p v c) {d : ℂ} (hd : d ≠ 0) (hv : 0 ≤ ⟪v, d⟫_ℝ) :
    ∃ i, active a p v c i ∧ 0 < ⟪d, p i⟫_ℝ := by
  obtain ⟨t, ht, htv, hh⟩ := h.perturb d
  by_contra! hn
  have hle := h.outer _ htv (by
    intro i
    by_cases hi : active a p v c i
    · have hh' := mul_nonpos_of_nonneg_of_nonpos ht.le (hn i hi)
      rw [inner_add_left, real_inner_smul_left]
      unfold active at hi
      linarith
    · exact (hh i hi).le)
  have he := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul] at he
  nlinarith [mul_nonneg ht.le hv, sq_pos_of_pos (mul_pos (norm_pos_iff.mpr ht.ne')
    (norm_pos_iff.mpr hd))]

theorem width (h : Peak a p v c) {d : ℂ} (hd : d ≠ 0) :
    ∃ i j, active a p v c i ∧ active a p v c j ∧ ⟪d, p i⟫_ℝ ≠ ⟪d, p j⟫_ℝ := by
  rcases le_total 0 ⟪v, d⟫_ℝ with hv | hv
  · obtain ⟨i, hi, hi'⟩ := h.radial hd hv
    obtain ⟨j, hj, hj'⟩ := h.direction (-d)
    rw [inner_neg_left] at hj'
    exact ⟨i, j, hi, hj, by linarith⟩
  · obtain ⟨i, hi, hi'⟩ := h.radial (neg_ne_zero.mpr hd) (by rw [inner_neg_right]; linarith)
    obtain ⟨j, hj, hj'⟩ := h.direction d
    rw [inner_neg_left] at hi'
    exact ⟨i, j, hi, hj, by linarith⟩

theorem three (h : Peak a p v c) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ active a p v c i ∧ active a p v c j ∧
      active a p v c k := by
  obtain ⟨i, j, hi, hj, hij⟩ := h.width (d := 1) one_ne_zero
  have hne : p i ≠ p j := fun he => hij (by rw [he])
  let d := Complex.I * (p i - p j)
  have hd : d ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hne)
  have he : ⟪d, p i⟫_ℝ = ⟪d, p j⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_right]
    simp [d]
    ring
  obtain ⟨k, l, hk, hl, hkl⟩ := h.width hd
  have hu : ∃ r, active a p v c r ∧ ⟪d, p r⟫_ℝ ≠ ⟪d, p i⟫_ℝ := by
    by_cases hki : ⟪d, p k⟫_ℝ = ⟪d, p i⟫_ℝ
    · exact ⟨l, hl, fun hli => hkl (hki.trans hli.symm)⟩
    · exact ⟨k, hk, hki⟩
  obtain ⟨r, hr, hr'⟩ := hu
  exact ⟨i, j, r, fun h' => hne (congrArg p h'), fun h' => hr' (by rw [h']),
    fun h' => hr' (by rw [← h', he]), hi, hj, hr⟩

theorem hull (h : Peak a p v c) {u : Fin 3 → V}
    (hu : ∀ i, active a p v c i → i ∈ range u) :
    (0 : ℂ) ∈ convexHull ℝ (range (fun j => p (u j))) := by
  by_contra hn
  obtain ⟨f, t, ht, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((finite_range _).isClosed_convexHull ℝ) hn
  obtain ⟨d, rfl⟩ := (InnerProductSpace.toDual ℝ ℂ).surjective f
  rw [map_zero] at ht
  obtain ⟨i, hi, hd⟩ := h.direction (-d)
  obtain ⟨j, rfl⟩ := hu i hi
  have hh := hf _ (subset_convexHull ℝ _ (mem_range_self j))
  rw [InnerProductSpace.toDual_apply_apply] at hh
  rw [inner_neg_left] at hd
  linarith

end Peak

end WP.V5.Spectral.PlanarCutoffs.Mesh
