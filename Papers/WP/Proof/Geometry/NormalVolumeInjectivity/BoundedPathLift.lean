import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! A path lift through a local homeomorphism can be continued when the
partial lifts stay inside a fixed compact set. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped Topology

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

private theorem uniform_inverse_radius_of_isCompact {E X : Type*}
    [TopologicalSpace E] [MetricSpace X] {p : E → X} (hp : IsLocalHomeomorph p)
    {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∃ e : OpenPartialHomeomorph E X,
      x ∈ e.source ∧ p = e ∧ ball (p x) δ ⊆ e.target := by
  classical
  have hPCont : Continuous p := hp.continuous
  choose e heS heF using hp
  have hT (x : K) : p x ∈ (e x).target := by rw [heF x]; exact (e x).map_source (heS x)
  choose ε hε hεT using fun x : K ↦
    Metric.mem_nhds_iff.mp ((e x).open_target.mem_nhds (hT x))
  let U (x : K) := (e x).source ∩ p ⁻¹' ball (p x) (ε x / 2)
  have hU (x : K) : IsOpen (U x) :=
    (e x).open_source.inter (isOpen_ball.preimage hPCont)
  have hCover : K ⊆ ⋃ x : K, U x := by
    intro y hy
    have hx : (⟨y, hy⟩ : K).val ∈ U ⟨y, hy⟩ :=
      ⟨heS y, mem_ball_self (half_pos (hε ⟨y, hy⟩))⟩
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hx⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hCover
  have hsn : s.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨j, hJ⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hjs, _⟩ := mem_iUnion.mp hJ
    exact ⟨j, hjs⟩
  let δ := s.inf' hsn (fun x ↦ ε x / 2)
  have hδ : 0 < δ := by
    change 0 < s.inf' hsn (fun x ↦ ε x / 2)
    rw [Finset.lt_inf'_iff]
    exact fun x _ ↦ half_pos (hε x)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hjs, hxU⟩ := mem_iUnion.mp hj
  refine ⟨e j, hxU.1, heF j, ?_⟩
  intro y hy
  apply hεT j
  have hδj : δ ≤ ε j / 2 := Finset.inf'_le (fun x ↦ ε x / 2) hjs
  have hxNear : dist (p x) (p j) < ε j / 2 := hxU.2
  have hyNear : dist y (p x) < δ := hy
  exact (dist_triangle y (p x) (p j)).trans_lt (by linarith)

private theorem extend_lift_in_one_chart {E X : Type*}
    [TopologicalSpace E] [MetricSpace X]
    {p : E → X} {γ : ℝ → X} (hγ : Continuous γ) {x : E}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {δ : ℝ}
    (hShort : ∀ u ∈ Icc s t, dist (γ u) (γ s) < δ)
    {L : ℝ → E} (hL : ContinuousOn L (Icc 0 s)) (h0 : L 0 = x)
    (hEq : EqOn (p ∘ L) γ (Icc 0 s))
    {e : OpenPartialHomeomorph E X} (heSrc : L s ∈ e.source) (he : p = e)
    (heT : ball (p (L s)) δ ⊆ e.target) :
    ∃ L' : ℝ → E, ContinuousOn L' (Icc 0 t) ∧ L' 0 = x ∧ EqOn (p ∘ L') γ (Icc 0 t) := by
  classical
  let L' (u : ℝ) := if u ≤ s then L u else e.symm (γ u)
  have hAt : p (L s) = γ s := hEq ⟨hs, le_rfl⟩
  have hTarget : MapsTo γ (Icc s t) e.target := by
    intro u hu
    apply heT
    rw [hAt]
    exact hShort u hu
  have hStart : e.symm (γ s) = L s := by
    rw [← hAt, he, e.left_inv heSrc]
  have hL₁ : EqOn L' L (Icc 0 s) := fun u hu ↦ ite_eq_left hu.2
  have hL₂ : EqOn L' (e.symm ∘ γ) (Icc s t) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · subst u
      exact (ite_eq_left le_rfl : L' s = L s).trans hStart.symm
    · exact ite_eq_right h.not_ge
  have hL' : ContinuousOn L' (Icc 0 t) := by
    have h2 : ContinuousOn (e.symm ∘ γ) (Icc s t) :=
      e.continuousOn_symm.comp hγ.continuousOn hTarget
    rw [← Icc_union_Icc_eq_Icc hs hst]
    exact (hL.congr hL₁).union_of_isClosed (h2.congr hL₂) isClosed_Icc isClosed_Icc
  refine ⟨L', hL', (hL₁ ⟨le_rfl, hs⟩).trans h0, ?_⟩
  intro u hu
  by_cases hu₀ : u ≤ s
  · change p (L' u) = γ u
    rw [hL₁ ⟨hu.1, hu₀⟩]
    exact hEq ⟨hu.1, hu₀⟩
  · have hu' : u ∈ Icc s t := ⟨(lt_of_not_ge hu₀).le, hu.2⟩
    change p (L' u) = γ u
    rw [hL₂ hu']
    change p (e.symm (γ u)) = γ u
    rw [he, e.right_inv (hTarget hu')]

/-- Continue a lift to the entire time interval using a finite uniform
subdivision of the path. The bound on partial lifts only concerns their
actual image on the shortened time interval. -/
theorem exists_path_lift_of_compact_prefix_bounds {E X : Type*}
    [TopologicalSpace E] [MetricSpace X] {p : E → X} (hp : IsLocalHomeomorph p)
    {γ : ℝ → X} (hγ : Continuous γ) {x : E} (hx0 : p x = γ 0)
    {K : Set E} (hK : IsCompact K) (hxK : x ∈ K)
    (hBound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ L : ℝ → E, ContinuousOn L (Icc 0 t) →
      L 0 = x → EqOn (p ∘ L) γ (Icc 0 t) → MapsTo L (Icc 0 t) K) :
    ∃ L : ℝ → E, ContinuousOn L (Icc 0 1) ∧ L 0 = x ∧ EqOn (p ∘ L) γ (Icc 0 1) := by
  obtain ⟨δ, hδ, hUniform⟩ := uniform_inverse_radius_of_isCompact hp hK ⟨x, hxK⟩
  have hγUni : UniformContinuousOn γ (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ.continuousOn
  obtain ⟨η, hη, hγStep⟩ := Metric.uniformContinuousOn_iff.mp hγUni δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  let T (n : ℕ) := (n : ℝ) / ((N : ℝ) + 1)
  have hD : 0 < (N : ℝ) + 1 := by positivity
  have hZero : T 0 = 0 := by simp [T]
  have hOne : T (N + 1) = 1 := by simp [T, hD.ne']
  have hT (n : ℕ) (hn : n ≤ N + 1) : T n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hD.le, (div_le_one hD).mpr ?_⟩
    exact_mod_cast hn
  have hM (n : ℕ) : T n ≤ T (n + 1) := div_le_div_of_nonneg_right (by push_cast; linarith) hD.le
  have hStep (n : ℕ) (hn : n + 1 ≤ N + 1) (t : ℝ) (ht : t ∈ Icc (T n) (T (n + 1))) :
      dist (γ t) (γ (T n)) < δ := by
    have hn' : n ≤ N + 1 := (Nat.le_succ n).trans hn
    have hIt : t ∈ Icc (0 : ℝ) 1 := ⟨(hT n hn').1.trans ht.1, ht.2.trans (hT _ hn).2⟩
    apply hγStep t hIt (T n) (hT n hn')
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hDiff : T (n + 1) - T n = 1 / ((N : ℝ) + 1) := by
      dsimp [T]
      rw [← sub_div]
      push_cast
      ring
    exact ((sub_le_sub_right ht.2 (T n)).trans_eq hDiff).trans_lt hN
  have H (n : ℕ) (hn : n ≤ N + 1) :
      ∃ L : ℝ → E, ContinuousOn L (Icc 0 (T n)) ∧ L 0 = x ∧ EqOn (p ∘ L) γ (Icc 0 (T n)) := by
    induction n with
    | zero =>
      rw [hZero]
      refine ⟨fun _ : ℝ ↦ x, continuousOn_const, rfl, ?_⟩
      intro u hu
      have hu0 : u = 0 := le_antisymm hu.2 hu.1
      simpa only [hu0, comp_apply] using hx0
    | succ n ih =>
      have hn' : n ≤ N + 1 := (Nat.le_succ n).trans hn
      obtain ⟨L, hL, hL0, hEq⟩ := ih hn'
      have hTn := hT n hn'
      have htL : L (T n) ∈ K :=
        hBound (T n) hTn L hL hL0 hEq ⟨hTn.1, le_rfl⟩
      obtain ⟨e, hS, hP, hRange⟩ := hUniform (L (T n)) htL
      exact extend_lift_in_one_chart hγ hTn.1 (hM n) (hStep n hn) hL hL0 hEq hS hP hRange
  simpa only [hOne] using H (N + 1) le_rfl

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
