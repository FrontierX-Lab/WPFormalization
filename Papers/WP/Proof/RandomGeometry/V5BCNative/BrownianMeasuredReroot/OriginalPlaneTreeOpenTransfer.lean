import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFiniteObservation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArmSeparation

/-! A finite upper bound passes to arbitrary outer events whenever every
sequence of finite observations approaching a good point eventually witnesses
the finite event. The required precision may depend on the limiting sample. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann

abbrev Test := ℕ → (n : ℕ) → Input n → Prop

def Persists (P : Test) (p : Observation) : Prop :=
  ∀ᶠ l in atTop, ∀ (m : ℕ → ℕ) (x : ∀ r, Input (m r)), Tendsto m atTop atTop →
    Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p) → ∀ᶠ r in atTop, P l (m r) (x r)

private def safe (P : Test) (l N : ℕ) : Set Observation :=
  (closure {p | ∃ (n : ℕ) (_ : N ≤ n) (x : Input n), p = observe n x ∧ ¬P l n x})ᶜ

private theorem persists_safe {P : Test} {p : Observation} (hp : Persists P p) :
    ∀ᶠ l in atTop, p ∈ ⋃ N, safe P l N := by
  filter_upwards [hp] with l hl
  by_contra h
  have hb (r : ℕ) : ∃ (n : ℕ) (x : Input n), r ≤ n ∧ ¬P l n x ∧
      dist (observe n x) p < tolerance r := by
    have hm : p ∉ safe P l r := fun he => h (mem_iUnion.mpr ⟨r, he⟩)
    rw [safe, notMem_compl_iff] at hm
    obtain ⟨_, ⟨n, hn, x, rfl, hx⟩, hd⟩ :=
      Metric.mem_closure_iff.mp hm _ (tolerance_pos r)
    exact ⟨n, x, hn, hx, (dist_comm _ _).trans_lt hd⟩
  choose m x hm hx hd using hb
  have ht : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun r => (hd r).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, hr⟩ := (hl m x (tendsto_atTop_mono hm tendsto_id) ht).exists
  exact hx r hr

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
  {P : Test} {c : ℝ} {l : ℕ}

private theorem safe_bound (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (hc : 0 ≤ c) (h : ∀ᶠ n in atTop, empirical n {x | P l n x} ≤ c) (N : ℕ) :
    observedLaw μ (safe P l N) ≤ ENNReal.ofReal c := by
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr ?_
  have ho : IsOpen (safe P l N) := isClosed_closure.isOpen_compl
  apply transfer_open (observationLaw_limit hφ hμ) ho hc
  apply Eventually.frequently
  filter_upwards [hφ.eventually h, hφ.eventually (eventually_ge_atTop N)] with r hr hn
  rw [observationLaw_apply]
  apply le_trans _ hr
  apply empirical_mono
  intro x hx
  by_contra hbad
  exact hx (subset_closure ⟨φ r, hn, x, rfl, hbad⟩)

theorem transfer_observations (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (hc : 0 ≤ c) (h : ∀ᶠ l in atTop, ∀ᶠ n in atTop, empirical n {x | P l n x} ≤ c)
    {S : Set Observation} (hs : ∀ᵐ p ∂observedLaw μ, p ∈ S → Persists P p) :
    (observedLaw μ).real S ≤ c := by
  let B (l : ℕ) := ⋃ N, safe P l N
  let T (L : ℕ) := ⋂ l ≥ L, B l
  have ht : Monotone T := by
    intro i j hij p hp
    exact mem_iInter₂.mpr fun l hl => mem_iInter₂.mp hp l (hij.trans hl)
  have he : observedLaw μ S ≤ observedLaw μ (⋃ L, T L) := by
    apply measure_mono_ae
    filter_upwards [hs] with p hp hu
    obtain ⟨L, hL⟩ := eventually_atTop.1 (persists_safe (hp hu))
    exact mem_iUnion.mpr ⟨L, mem_iInter₂.mpr fun l hl => hL l hl⟩
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mp (he.trans ?_)
  rw [ht.measure_iUnion]
  refine iSup_le fun L => ?_
  obtain ⟨l, hl, h'⟩ := ((eventually_ge_atTop L).and h).exists
  have hm : Monotone (safe P l) := by
    intro i j hij
    apply compl_subset_compl.mpr
    apply closure_mono
    rintro _ ⟨n, hn, x, rfl, hx⟩
    exact ⟨n, hij.trans hn, x, rfl, hx⟩
  have hi : T L ⊆ B l := fun _ hp => mem_iInter₂.mp hp l hl
  refine (measure_mono hi).trans ?_
  rw [show B l = ⋃ N, safe P l N from rfl, hm.measure_iUnion]
  exact iSup_le (safe_bound hφ hμ hc h')

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
