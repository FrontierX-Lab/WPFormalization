import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOpenTransfer
import Batteries.Tactic.OpenPrivate

/-! Outer probability transfer along the selected subsequence. A
diagonal argument lets the precision depend on the sample. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann
open private safe from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOpenTransfer
open private ae_nonzero from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointIsometry

theorem tolerance_anti : Antitone tolerance := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _)

private theorem large_safe {p : Observation} {A R S T : ℝ} {k j : ℕ} (B : ℕ)
    (hp : p.2 ≠ 0) (hw : uniformInverse p.1) (hA : 0 < A) (hS : 0 ≤ S)
    (he : p ∈ largeDifference A k j T R S) :
    ∀ᶠ l in atTop, p ∈ ⋃ N, safe (verticalFailure A k j B T) l N := by
  by_contra hn
  have hb (r : ℕ) : ∃ (n : ℕ) (x : Input n), r ≤ n ∧
      controlled (Nat.succ_pos n) x.1.1 (tolerance r) ∧ verticalMesh n x A k j B T ∧
      dist (observe n x) p < tolerance r := by
    obtain ⟨l, hl, h⟩ := frequently_atTop.mp (not_eventually.mp hn) r
    have hm : p ∉ safe (verticalFailure A k j B T) l r :=
      fun ht => h (mem_iUnion.mpr ⟨r, ht⟩)
    rw [safe, notMem_compl_iff] at hm
    obtain ⟨_, ⟨n, hN, x, rfl, hx⟩, hd⟩ :=
      Metric.mem_closure_iff.mp hm _ (tolerance_pos r)
    simp only [verticalFailure, not_or, not_not] at hx
    obtain ⟨⟨d, hd', h₁, h₂⟩, hv⟩ := hx
    exact ⟨n, x, hN, ⟨d, hd', h₁.trans (tolerance_anti hl), h₂⟩, hv,
      (dist_comm _ _).trans_lt hd⟩
  choose m x hm hc hv hd using hb
  have ht : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun r => (hd r).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine mesh_limit hp hw (tendsto_atTop_mono hm tendsto_id) ht ?_ hv hA hS he
  intro η hη
  have hz : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hz.eventually (gt_mem_nhds hη)] with r hr
  obtain ⟨d, hd', h₁, h₂⟩ := hc r
  exact ⟨d, hd', h₁.trans (le_of_lt hr), h₂⟩

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
  {P : Test} {c : ℝ} {l : ℕ}

private theorem along_bound (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (hc : 0 ≤ c) (h : ∀ᶠ n in atTop,
      empirical (φ n) {x | P l (φ n) x} ≤ c) (N : ℕ) :
    observedLaw μ (safe P l N) ≤ ENNReal.ofReal c := by
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hc).mpr ?_
  have ho : IsOpen (safe P l N) := isClosed_closure.isOpen_compl
  apply transfer_open (observationLaw_limit hφ hμ) ho hc
  apply Eventually.frequently
  filter_upwards [h, hφ.eventually (eventually_ge_atTop N)] with r hr hn
  rw [observationLaw_apply]
  apply le_trans _ hr
  apply empirical_mono
  intro x hx
  by_contra hbad
  exact hx (subset_closure ⟨φ r, hn, x, rfl, hbad⟩)

private theorem transfer_along (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    (hc : 0 ≤ c) (h : ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      empirical (φ n) {x | P l (φ n) x} ≤ c)
    {S : Set Observation} (hs : ∀ᵐ p ∂observedLaw μ, p ∈ S →
      ∀ᶠ l in atTop, p ∈ ⋃ N, safe P l N) :
    (observedLaw μ).real S ≤ c := by
  let B (l : ℕ) := ⋃ N, safe P l N
  let T (L : ℕ) := ⋂ l ≥ L, B l
  have ht : Monotone T := by
    intro i j hij p hp
    exact mem_iInter₂.mpr fun l hl => mem_iInter₂.mp hp l (hij.trans hl)
  have he : observedLaw μ S ≤ observedLaw μ (⋃ L, T L) := by
    apply measure_mono_ae
    filter_upwards [hs] with p hp hu
    obtain ⟨L, hL⟩ := eventually_atTop.1 (hp hu)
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
  exact iSup_le (along_bound hφ hμ hc h')

theorem largeDifference_bound (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ))
    {A R S T : ℝ} {k j B : ℕ} (hA : 0 < A) (hS : 0 ≤ S) (hc : 0 ≤ c)
    (h : ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      empirical (φ n) {x | verticalFailure A k j B T l (φ n) x} ≤ c) :
    (observedLaw μ).real (largeDifference A k j T R S) ≤ c := by
  refine transfer_along hφ hμ hc h ?_
  have ha : MeasurePreserving Prod.fst (observedLaw μ) μ.toMeasure := measurePreserving_fst
  filter_upwards [ae_nonzero μ, ha.quasiMeasurePreserving.ae (ae_uniformInverse hφ hμ)]
    with p hp hw
  exact large_safe B hp hw hA hS

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
