import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Tactic

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.Analysis
open Complex Metric Function

/-- A nonzero entire function has finite order at every point. -/
theorem entire_meromorphicOrderAt_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ a, f a ≠ 0) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by
  obtain ⟨a, ha⟩ := hne
  have hf' : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  apply hf'.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ a) (Set.mem_univ z)
  rw [(hf.analyticAt a).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr ha]
  simp

/-- On a domain where an analytic function is nowhere locally zero, its divisor support
is precisely its actual zero set. -/
theorem mem_divisor_support_iff {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U)
    (hfinite : ∀ z ∈ U, meromorphicOrderAt f z ≠ ⊤) (z : ℂ) :
    z ∈ (MeromorphicOn.divisor f U).support ↔ z ∈ U ∧ f z = 0 := by
  constructor
  · intro hz
    have hzu := (MeromorphicOn.divisor f U).supportWithinDomain hz
    refine ⟨hzu, ?_⟩
    by_contra hn
    have ho := (hf z hzu).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn
    have hd : MeromorphicOn.divisor f U z = 0 := by
      rw [hf.meromorphicOn.divisor_apply hzu, ho]; simp
    exact hz hd
  · rintro ⟨hzu, hz⟩ hd
    have hco : ((MeromorphicOn.divisor f U z : ℤ) : WithTop ℤ) = meromorphicOrderAt f z := by
      rw [hf.meromorphicOn.divisor_apply hzu]
      exact WithTop.coe_untop₀_of_ne_top (hfinite z hzu)
    have ho : meromorphicOrderAt f z = 0 := by simpa [hd] using hco.symm
    exact (hf z hzu).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho hz

/-- Divisor coefficient one is equivalent to an actual simple analytic zero. -/
theorem divisor_eq_one_iff_simple_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z ∈ U) :
    MeromorphicOn.divisor f U z = 1 ↔ f z = 0 ∧ deriv f z ≠ 0 := by
  constructor
  · intro hd
    have han : analyticOrderAt f z ≠ ⊤ := by
      intro htop
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, htop] at hd
      simp at hd
    lift analyticOrderAt f z to ℕ using han with n hn
    have hd' : (n : ℤ) = 1 := by
      simpa [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, ← hn] using hd
    have hn1 : n = 1 := by exact_mod_cast hd'
    have ho : analyticOrderAt f z = 1 := by rw [← hn, hn1]; rfl
    refine ⟨(hf z hz).analyticOrderAt_ne_zero.mp (by rw [ho]; simp), ?_⟩
    apply (hf z hz).deriv.analyticOrderAt_eq_zero.mp
    exact analyticOrderAt_deriv_of_pos (hf z hz) (n := 0) (by simpa using ho)
  · rintro ⟨hzero, hderiv⟩
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz,
      (hf z hz).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv]
    simp

/-- If a finitely supported nonnegative integer weight has total mass `card ι`,
then any injective `ι`-indexed family of positive-weight points exhausts its support,
and each of those weights is exactly one. -/
theorem finite_nonnegative_weight_exhaustion {α ι : Type*} [Fintype ι]
    (d : α → ℤ) (hd : d.HasFiniteSupport) (hnonneg : ∀ z, 0 ≤ d z)
    (roots : ι → α) (hinj : Function.Injective roots)
    (hroots : ∀ i, d (roots i) ≠ 0)
    (hsum : (∑ᶠ z, d z) = Fintype.card ι) :
    (∀ i, d (roots i) = 1) ∧ (∀ z, d z ≠ 0 → ∃ i, z = roots i) := by
  classical
  let S := hd.toFinset
  let T := Finset.univ.image roots
  have hTS : T ⊆ S := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hd.mem_toFinset.mpr (hroots i)
  have hTcard : T.card = Fintype.card ι := by
    exact Finset.card_image_of_injective _ hinj
  have hpos : ∀ z ∈ S, (1 : ℤ) ≤ d z := by
    intro z hz
    have hne : d z ≠ 0 := hd.mem_toFinset.mp hz
    have hnon := hnonneg z
    omega
  have hsum' : (∑ z ∈ S, d z) = Fintype.card ι := by
    simpa only [S, finsum_eq_sum _ hd] using hsum
  have hcard : S.card ≤ T.card := by
    have hh : (S.card : ℤ) ≤ ∑ z ∈ S, d z := by
      calc
        _ = ∑ z ∈ S, (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum hpos
    rw [hsum', ← hTcard] at hh
    exact_mod_cast hh
  have hST : S = T := (Finset.eq_of_subset_of_card_le hTS hcard).symm
  have hone : ∀ z ∈ S, d z = 1 := by
    have htotal : (∑ z ∈ S, (1 : ℤ)) = ∑ z ∈ S, d z := by
      rw [hsum']; simp [hST, hTcard]
    have hh := (Finset.sum_eq_sum_iff_of_le hpos).mp htotal
    exact fun z hz => (hh z hz).symm
  constructor
  · intro i
    exact hone _ (hd.mem_toFinset.mpr (hroots i))
  · intro z hz
    have hzS : z ∈ S := hd.mem_toFinset.mpr hz
    rw [hST] at hzS
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hzS
    exact ⟨i, hi.symm⟩

/-- Nonvanishing on the boundary removes boundary points from the actual divisor support. -/
theorem mem_closedBall_divisor_support_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (R : ℝ) (hR : 0 < R)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0) (z : ℂ) :
    z ∈ (MeromorphicOn.divisor f (Metric.closedBall (0 : ℂ) R)).support ↔
      ‖z‖ < R ∧ f z = 0 := by
  have hRs : (R : ℂ) ∈ Metric.sphere (0 : ℂ) R := by
    simp [Complex.norm_real, abs_of_pos hR]
  rw [mem_divisor_support_iff (fun z _ => hf.analyticAt z)
    (fun z _ => entire_meromorphicOrderAt_ne_top hf ⟨R, hb _ hRs⟩ z)]
  constructor
  · rintro ⟨hz, hzero⟩
    refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz) ?_, hzero⟩
    intro he
    exact hb z (by simpa [Metric.mem_sphere] using he) hzero
  · rintro ⟨hz, hzero⟩
    exact ⟨mem_closedBall_zero_iff.mpr hz.le, hzero⟩

/-- An exhaustive injective catalog of simple zeros gives the exact divisor count. -/
theorem divisor_sum_eq_card_of_simple_zero_catalog {ι : Type*} [Fintype ι]
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (R : ℝ) (hR : 0 < R)
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, f z ≠ 0)
    (roots : ι → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ i, ‖roots i‖ < R ∧ f (roots i) = 0 ∧ deriv f (roots i) ≠ 0)
    (hexhaust : ∀ z, ‖z‖ < R → f z = 0 → ∃ i, z = roots i) :
    (∑ᶠ z, MeromorphicOn.divisor f (Metric.closedBall 0 R) z) = Fintype.card ι := by
  classical
  have hsupport : (MeromorphicOn.divisor f (Metric.closedBall 0 R)).support ⊆
      (Finset.univ.image roots : Finset ℂ) := by
    intro z hz
    obtain ⟨hzin, hz0⟩ := (mem_closedBall_divisor_support_iff hf R hR hb z).mp hz
    obtain ⟨i, rfl⟩ := hexhaust z hzin hz0
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupport, Finset.sum_image]
  · have hd : ∀ i, MeromorphicOn.divisor f (Metric.closedBall 0 R) (roots i) = 1 := by
      intro i
      exact (divisor_eq_one_iff_simple_zero (fun z _ => hf.analyticAt z)
        (mem_closedBall_zero_iff.mpr (hroots i).1.le)).mpr (hroots i).2
    simp [hd]
  · exact fun i _ j _ hij => hinj hij

end WP.Analysis
