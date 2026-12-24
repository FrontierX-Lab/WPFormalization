import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorAlgebra
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
namespace WP.Analysis.PainleveMirror
open Filter
open scoped Topology

/-- The actual function recovered from a regularizing coordinate. -/
def toPainleve (t : ℂ → ℂ) (z : ℂ) : ℂ := t z ^ (-2 : ℤ)

theorem hasDerivAt_toPainleve {t : ℂ → ℂ} {q z : ℂ}
    (ht : HasDerivAt t (thetaField z (t z) q) z) (ht₀ : t z ≠ 0) :
    HasDerivAt (toPainleve t) (velocity z (t z) q) z := by
  have h := (hasDerivAt_zpow (-2 : ℤ) (t z) (Or.inl ht₀)).comp z ht
  norm_num only [Int.cast_neg, Int.cast_ofNat, show (-2 : ℤ) - 1 = -3 by omega] at h
  rw [velocity_thetaField z (t z) q ht₀] at h
  exact h

theorem hasDerivAt_velocity {t q : ℂ → ℂ} {a b z : ℂ}
    (ht : HasDerivAt t a z) (hq : HasDerivAt q b z) (ht₀ : t z ≠ 0) :
    HasDerivAt (fun w => velocity w (t w) (q w))
      (3 * t z + (6 * t z ^ (-4 : ℤ) + 3 * z + 6 * t z + 3 * q z * t z ^ 2) * a +
        t z ^ 3 * b) z := by
  have h₁ := ((hasDerivAt_zpow (-3 : ℤ) (t z) (Or.inl ht₀)).comp z ht).const_mul (-2 : ℂ)
  have h₂ := ((hasDerivAt_id z).mul ht).const_mul (3 : ℂ)
  have h₃ := (ht.pow 2).const_mul (3 : ℂ)
  have h₄ := hq.mul (ht.pow 3)
  have h := ((h₁.add h₂).add h₃).add h₄
  convert h using 1
  · funext w
    simp only [velocity, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply, id_eq]
    ring
  · norm_num
    ring

/-- A genuine solution of the polynomial mirror system maps to an actual
Painlevé solution wherever the regularizing coordinate is nonzero. -/
theorem toPainleve_ode {t q : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U)
    (ht : ∀ z ∈ U, HasDerivAt t (thetaField z (t z) (q z)) z)
    (hq : ∀ z ∈ U, HasDerivAt q (xiField z (t z) (q z)) z)
    {z : ℂ} (hz : z ∈ U) (ht₀ : t z ≠ 0) :
    deriv (deriv (toPainleve t)) z = 6 * toPainleve t z ^ 2 - 6 * z := by
  have heq : deriv (toPainleve t) =ᶠ[𝓝 z] fun w => velocity w (t w) (q w) := by
    filter_upwards [hU.mem_nhds hz, (ht z hz).continuousAt.eventually_ne ht₀] with w hw hwt
    exact (hasDerivAt_toPainleve (ht w hw) hwt).deriv
  rw [heq.deriv_eq, (hasDerivAt_velocity (ht z hz) (hq z hz) ht₀).deriv]
  exact velocity_differential z (t z) (q z) ht₀

theorem toPainleve_meromorphic {t : ℂ → ℂ} {U : Set ℂ}
    (ht : AnalyticOnNhd ℂ t U) : MeromorphicOn (toPainleve t) U := by
  intro z hz
  exact (ht z hz).meromorphicAt.zpow (-2)

theorem toPainleve_analytic {t : ℂ → ℂ} {z : ℂ}
    (ht : AnalyticAt ℂ t z) (ht₀ : t z ≠ 0) : AnalyticAt ℂ (toPainleve t) z :=
  ht.zpow ht₀

/-- At a zero of theta the polynomial system has theta'=1; its recovered
meromorphic solution therefore has a genuine double pole. -/
theorem toPainleve_pole_order {t : ℂ → ℂ} {q p : ℂ}
    (ht : AnalyticAt ℂ t p) (ht₀ : t p = 0)
    (ht' : HasDerivAt t (thetaField p (t p) q) p) :
    meromorphicOrderAt (toPainleve t) p = (-2 : ℤ) := by
  have hd : deriv t p = 1 := by simpa [ht₀] using ht'.deriv
  have ho := ht.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ht₀ (by rw [hd]; norm_num)
  change meromorphicOrderAt (t ^ (-2 : ℤ)) p = _
  rw [meromorphicOrderAt_zpow ht.meromorphicAt, ht.meromorphicOrderAt_eq, ho]
  norm_num

end WP.Analysis.PainleveMirror
