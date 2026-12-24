import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

/-! Strict decrease before and strict increase after the physical center
make its location continuous from the scalar evaluated twist fibres. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace WP.V5.BoundaryRelabelProposal

/-- The center varies continuously whenever the evaluated real fibres are
continuous in the parameter and strictly monotone on either side. -/
theorem continuous_of_strict_twist_centres {T : Type*} [TopologicalSpace T]
    {f : T → ℝ → ℝ} {q : T → ℝ}
    (hf : ∀ t : ℝ, Continuous (fun x => f x t))
    (hLeft : ∀ x, StrictAntiOn (f x) (Iic (q x)))
    (hRight : ∀ x, StrictMonoOn (f x) (Ici (q x))) :
    Continuous q := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_order.2
  constructor
  · intro l hl
    have h0 : f x (q x) < f x l := hLeft x hl.le (mem_Iic.mpr le_rfl) hl
    have hOpen := isOpen_lt (hf (q x)) (hf l)
    have hNear : ∀ᶠ y in 𝓝 x, f y (q x) < f y l := hOpen.mem_nhds h0
    filter_upwards [hNear] with y hy
    by_contra! hly
    exact (not_lt_of_ge hy.le) (hRight y hly (hly.trans hl.le) hl)
  · intro r hr
    have h0 : f x (q x) < f x r := hRight x (mem_Ici.mpr le_rfl) hr.le hr
    have hOpen := isOpen_lt (hf (q x)) (hf r)
    have hNear : ∀ᶠ y in 𝓝 x, f y (q x) < f y r := hOpen.mem_nhds h0
    filter_upwards [hNear] with y hy
    by_contra! hry
    exact (not_lt_of_ge hy.le) (hLeft y (hr.le.trans hry) hry hr)

/-- The strict physical center is the unique global minimizer of its
evaluated fibre. -/
theorem is_unique_minimum_of_strict_twist_centre {f : ℝ → ℝ} {q : ℝ}
    (hLeft : StrictAntiOn f (Iic q)) (hRight : StrictMonoOn f (Ici q)) :
    ∃! t : ℝ, ∀ s : ℝ, f t ≤ f s := by
  have hStrict (t : ℝ) (ht : t ≠ q) : f q < f t := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact hLeft h.le (mem_Iic.mpr le_rfl) h
    · exact hRight (mem_Ici.mpr le_rfl) h.le h
  refine ⟨q, fun t => ?_, ?_⟩
  · by_cases ht : t = q
    · rw [ht]
    · exact (hStrict t ht).le
  · intro t ht
    by_contra h
    exact (not_lt_of_ge (ht q)) (hStrict t h)

/-- A transverse physical length that is unchanged by spectator twists
gives continuous real center times with the exact signed covariance. -/
theorem continuous_transverse_twist_centres {I X : Type*} [DecidableEq I] [TopologicalSpace X]
    (F : I → X × ℝ → X) (length : I → X → ℝ)
    (hF : ∀ i, Continuous (F i)) (hLength : ∀ i, Continuous (length i))
    (hAdd : ∀ i x s t, F i (F i (x, s), t) = F i (x, s + t))
    (hCommute : ∀ i j x s t, i ≠ j → F i (F j (x, s), t) = F j (F i (x, t), s))
    (hSpectator : ∀ i j x t, i ≠ j → length i (F j (x, t)) = length i x)
    (hCentre : ∀ i x, ∃ q : ℝ,
      StrictAntiOn (fun t : ℝ => length i (F i (x, t))) (Iic q) ∧
      StrictMonoOn (fun t : ℝ => length i (F i (x, t))) (Ici q)) :
    ∃ q : I → X → ℝ, (∀ i, Continuous (q i)) ∧
      ∀ i j x t, q i (F j (x, t)) = q i x - if i = j then t else 0 := by
  classical
  choose q hL hR using hCentre
  refine ⟨q, fun i => continuous_of_strict_twist_centres
    (fun t => (hLength i).comp ((hF i).comp (continuous_id.prodMk continuous_const)))
    (hL i) (hR i), ?_⟩
  have hWeak (i : I) (x : X) (t : ℝ) :
      length i (F i (x, q i x)) ≤ length i (F i (x, t)) := by
    rcases le_or_gt t (q i x) with h | h
    · exact (hL i x).antitoneOn h (mem_Iic.mpr le_rfl) h
    · exact (hR i x).monotoneOn (mem_Ici.mpr le_rfl) h.le h.le
  intro i j x t
  have hUnique := is_unique_minimum_of_strict_twist_centre (hL i (F j (x, t))) (hR i (F j (x, t)))
  apply hUnique.unique (hWeak i (F j (x, t)))
  intro s
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, hAdd, hAdd, show t + (q i x - t) = q i x by ring]
    exact hWeak i x (t + s)
  · rw [ite_eq_right hij, sub_zero, hCommute i j x t (q i x) hij, hCommute i j x t s hij,
      hSpectator i j (F i (x, q i x)) t hij, hSpectator i j (F i (x, s)) t hij]
    exact hWeak i x s

end WP.V5.BoundaryRelabelProposal
