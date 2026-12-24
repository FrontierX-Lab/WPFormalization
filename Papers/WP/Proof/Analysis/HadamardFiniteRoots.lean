import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-! Exact identification of finite canonical divisors with enumerated simple roots. -/
noncomputable section
namespace WP.Analysis
open Metric MeromorphicOn Complex
open scoped Topology

/-- At any enumerated simple root inside the ball, the actual divisor is one. -/
theorem divisor_at_simple_root
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a : ℂ)
    (ha : f a = 0) (ha' : deriv f a ≠ 0) (R : ℝ) (hR : ‖a‖ < R) :
    divisor f (ball 0 R) a = 1 := by
  have han : AnalyticOnNhd ℂ f (ball 0 R) := fun z _ => hf.analyticAt z
  rw [han.divisor_apply (mem_ball_zero_iff.mpr hR),
    (hf.analyticAt a).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ha ha']
  simp

/-- The support of the actual divisor is exactly any finite catalogue of all
simple roots in the ball. This is an identification, not a replacement divisor. -/
theorem simple_divisor_support_eq
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (roots : ℕ → ℂ) (hroots : ∀ z, f z = 0 ↔ ∃ n, z = roots n)
    (hsimple : ∀ n, deriv f (roots n) ≠ 0)
    (R : ℝ) (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R) :
    (divisor f (ball 0 R)).support = (s.image roots : Set ℂ) := by
  classical
  ext z
  constructor
  · intro hz
    have hzR : z ∈ ball 0 R := (divisor f (ball 0 R)).supportWithinDomain hz
    have hfz : f z = 0 := by
      by_contra h
      have han : AnalyticOnNhd ℂ f (ball 0 R) := fun z _ => hf.analyticAt z
      have hD : divisor f (ball 0 R) z = 0 := by
        rw [han.divisor_apply hzR, (hf.analyticAt z).analyticOrderAt_eq_zero.mpr h]
        simp
      exact hz hD
    obtain ⟨n, rfl⟩ := (hroots z).mp hfz
    exact Finset.mem_image.mpr ⟨n, (hs n).mpr (mem_ball_zero_iff.mp hzR), rfl⟩
  · intro hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    change divisor f (ball 0 R) (roots n) ≠ 0
    rw [divisor_at_simple_root f hf (roots n) ((hroots _).mpr ⟨n, rfl⟩)
      (hsimple n) R ((hs n).mp hn)]
    norm_num

/-- The finite canonical product from Mathlib's divisor is precisely the
product of the same factors over the supplied root enumeration. -/
theorem canonical_divisor_prod_eq_roots
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ z, f z = 0 ↔ ∃ n, z = roots n)
    (hsimple : ∀ n, deriv f (roots n) ≠ 0)
    (R : ℝ) (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R) (z : ℂ) :
    (∏ᶠ a, (canonicalFactor R a z) ^ (divisor f (ball 0 R) a)) =
      ∏ n ∈ s, canonicalFactor R (roots n) z := by
  classical
  rw [finprod_eq_prod_of_mulSupport_subset (s := s.image roots)]
  · rw [Finset.prod_image (fun a _ b _ h => hinj h)]
    apply Finset.prod_congr rfl
    intro n hn
    rw [divisor_at_simple_root f hf (roots n) ((hroots _).mpr ⟨n, rfl⟩)
      (hsimple n) R ((hs n).mp hn), zpow_one]
  · intro a ha
    have hD : divisor f (ball 0 R) a ≠ 0 := by
      intro h
      exact ha (by simp [h])
    rw [← simple_divisor_support_eq f hf roots hroots hsimple R s hs]
    exact hD

/-- Arbitrarily large circles avoid every root of a countable enumeration. -/
theorem exists_root_free_radius (roots : ℕ → ℂ) (r : ℝ) :
    ∃ R : ℝ, r < R ∧ R < r + 1 ∧ ∀ n, ‖roots n‖ ≠ R := by
  have hd : Dense (Set.range (fun n => ‖roots n‖))ᶜ :=
    (Set.countable_range (fun n => ‖roots n‖)).dense_compl (𝕜 := ℝ)
  obtain ⟨R, hR, hnot⟩ := hd.inter_open_nonempty (Set.Ioo r (r + 1)) isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by linarith))
  refine ⟨R, hR.1, hR.2, ?_⟩
  intro n hn
  exact hnot ⟨n, hn⟩

end WP.Analysis

namespace WP.Analysis
open Metric MeromorphicOn Complex

/-- Exact algebra relating a canonical factor to a genus-zero factor and its
finite-radius correction. -/
theorem canonicalFactor_mul_linear (R : ℝ) (hR : 0 < R) (a z : ℂ)
    (ha : a ≠ 0) (hz : z ≠ a) :
    canonicalFactor R a z * (1 - z / a) =
      canonicalFactor R a 0 * (1 - (starRingEnd ℂ) a * z / (R : ℂ) ^ 2) := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  simp only [canonicalFactor_apply]
  field_simp
  ring

/-- The finite canonical decomposition, evaluated away from zeros, has exactly
the enumerated simple-root product. -/
theorem ecanonicalDecomp_eval_simple_roots
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f)
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ z, f z = 0 ↔ ∃ n, z = roots n)
    (hsimple : ∀ n, deriv f (roots n) ≠ 0)
    (R : ℝ) (hR : 0 < R) (hboundary : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R)
    (D : ECanonicalDecomp f g R) (z : ℂ) (hz : z ∈ closedBall 0 R) (hfz : f z ≠ 0) :
    g z = (∏ n ∈ s, canonicalFactor R (roots n) z) * f z := by
  have horder : meromorphicOrderAt f z = 0 :=
    (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfz
  have he := D.eq_smul_meromorphicTrailingCoeffAt_of_meromorphicOrderAt hz horder hR
  have hboundaryDiv : divisor f (sphere (0 : ℂ) R) = 0 := by
    ext w
    by_cases hw : w ∈ sphere (0 : ℂ) R
    · have ho : meromorphicOrderAt f w = 0 :=
        (hf.analyticAt w).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hboundary w hw)
      rw [divisor_apply (fun w _ => (hf.analyticAt w).meromorphicAt) hw, ho]
      simp
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw]
  simpa only [hboundaryDiv, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    neg_zero, zpow_zero, finprod_one, mul_one, smul_eq_mul,
    (hf.analyticAt z).meromorphicTrailingCoeffAt_of_ne_zero hfz,
    canonical_divisor_prod_eq_roots f hf roots hinj hroots hsimple R s hs z] using he

/-- A normalized finite Blaschke factor times the finite genus-zero product
is the original normalized function times the finite-radius correction. -/
theorem finite_blaschke_normalized_identity
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ z, f z = 0 ↔ ∃ n, z = roots n)
    (hsimple : ∀ n, deriv f (roots n) ≠ 0)
    (R : ℝ) (hR : 0 < R) (hboundary : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R)
    (D : ECanonicalDecomp f g R) (z : ℂ) (hz : z ∈ ball 0 R) (hfz : f z ≠ 0) :
    (g z / g 0) * (∏ n ∈ s, (1 - z / roots n)) =
      (f z / f 0) * (∏ n ∈ s, (1 - (starRingEnd ℂ) (roots n) * z / (R : ℂ) ^ 2)) := by
  have hrootne (n : ℕ) : roots n ≠ 0 := by
    intro h
    exact hf0 (h ▸ (hroots (roots n)).mpr ⟨n, rfl⟩)
  have hzne (n : ℕ) : z ≠ roots n := fun h => hfz ((hroots z).mpr ⟨n, h⟩)
  have hz0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := by simpa using hR.le
  have hez := ecanonicalDecomp_eval_simple_roots f g hf roots hinj hroots hsimple
    R hR hboundary s hs D z (ball_subset_closedBall hz) hfz
  have he0 := ecanonicalDecomp_eval_simple_roots f g hf roots hinj hroots hsimple
    R hR hboundary s hs D 0 hz0 hf0
  have hp : (∏ n ∈ s, canonicalFactor R (roots n) z) *
      (∏ n ∈ s, (1 - z / roots n)) =
      (∏ n ∈ s, canonicalFactor R (roots n) 0) *
      (∏ n ∈ s, (1 - (starRingEnd ℂ) (roots n) * z / (R : ℂ) ^ 2)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun n _ => canonicalFactor_mul_linear R hR (roots n) z
      (hrootne n) (hzne n))
  have hg0 : g 0 ≠ 0 := D.ne_zero 0 hz0
  field_simp
  rw [hez, he0]
  simp only [mul_comm z]
  linear_combination (f z * f 0) * hp

end WP.Analysis
