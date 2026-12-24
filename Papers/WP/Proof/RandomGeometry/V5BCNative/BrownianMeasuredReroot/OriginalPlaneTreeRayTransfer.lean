import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRayEvent
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOpenTransfer
import Batteries.Tactic.OpenPrivate

/-! Transfer an aggregate event bound along the chosen size subsequence.
The finite events do not depend on the limiting configuration. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann
open private safe persists_safe from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOpenTransfer
open private ae_nonzero from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointIsometry

variable {A : ℝ} {k j i : ℕ} {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}

def rayFraction (A : ℝ) (k j i n : ℕ) : ℝ := empirical n {x | rayEvent A k j i n x}

theorem rayFraction_nonneg (A : ℝ) (k j i n : ℕ) : 0 ≤ rayFraction A k j i n := by
  unfold rayFraction
  rw [empirical_eq_card]
  positivity

theorem rayFraction_lower (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {c : ℝ} (h : c < (observedLaw μ).real (awayRay A k j i)) :
    ∀ᶠ n : ℕ in atTop, c < rayFraction A k j i (φ n) := by
  by_contra! hbad
  obtain ⟨n, hn⟩ := hbad.exists
  have hc := (rayFraction_nonneg _ _ _ _ _).trans hn
  let P : Test := fun _ n x => rayEvent A k j i n x
  have hm : Monotone (safe P 0) := by
    intro i j hij
    apply compl_subset_compl.mpr
    apply closure_mono
    rintro _ ⟨m, hm, x, rfl, hx⟩
    exact ⟨m, hij.trans hm, x, rfl, hx⟩
  have hs : observedLaw μ (awayRay A k j i) ≤ observedLaw μ (⋃ N, safe P 0 N) := by
    have hf : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
    apply measure_mono_ae
    filter_upwards [ae_nonzero μ, hf.quasiMeasurePreserving.ae (ae_metricBounds hφ hμ),
      hf.quasiMeasurePreserving.ae (ae_label_le hφ hμ)] with p hp hq hl he
    have hh : Persists P p := Eventually.of_forall fun _ _ _ hm hx =>
      eventual_rayEvent hq hl hp he hm hx
    obtain ⟨l, h'⟩ := (persists_safe hh).exists
    exact h'
  apply h.not_ge
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mp (hs.trans ?_)
  rw [hm.measure_iUnion]
  refine iSup_le fun N => ?_
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr ?_
  have ho : IsOpen (safe P 0 N) := isClosed_closure.isOpen_compl
  apply transfer_open (observationLaw_limit hφ hμ) ho hc
  refine (hbad.and_eventually (hφ.eventually (eventually_ge_atTop N))).mono ?_
  rintro r ⟨hr, hN⟩
  rw [observationLaw_apply]
  refine le_trans (empirical_mono _ ?_) hr
  intro x hx
  by_contra hnone
  exact hx (subset_closure ⟨φ r, hN, x, rfl, hnone⟩)

def raySum (A : ℝ) (k j n : ℕ) : ℝ := ∑ i ∈ Finset.range (2 ^ j), rayFraction A k j i n

theorem raySum_transfer (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {c : ℝ} (h : ∀ᶠ n : ℕ in atTop, raySum A k j (φ n) ≤ c) :
    (∑ i ∈ Finset.range (2 ^ j), (observedLaw μ).real (awayRay A k j i)) ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε / 2 ^ j
  have hd : 0 < d := by unfold d; positivity
  have hh (i : ℕ) : ∀ᶠ n : ℕ in atTop,
      (observedLaw μ).real (awayRay A k j i) ≤ rayFraction A k j i (φ n) + d := by
    filter_upwards [rayFraction_lower (A := A) (k := k) (j := j) (i := i)
      hφ hμ (sub_lt_self _ hd)] with n hn
    exact sub_le_iff_le_add.mp hn.le
  obtain ⟨n, hn, hh'⟩ := (h.and ((eventually_all_finset (Finset.range (2 ^ j))).mpr
    (fun i _ => hh i))).exists
  apply (Finset.sum_le_sum hh').trans
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold d
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]
  exact add_le_add_left hn _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
