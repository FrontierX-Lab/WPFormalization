import Papers.WP.Proof.Geometry.HyperbolicDirichletOrbit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter

namespace WP.Geometry.HyperbolicDirichlet

/-- The exact denominator-cleared difference of the two original Poincaré
cosh distances. Its sign is the sign of the genuine distance comparison. -/
def distancePolynomial (o q z : ℍ) : ℝ :=
  q.im * ((z.re - o.re) ^ 2 + z.im ^ 2 + o.im ^ 2) -
    o.im * ((z.re - q.re) ^ 2 + z.im ^ 2 + q.im ^ 2)

theorem distancePolynomial_expand (o q z : ℍ) :
    distancePolynomial o q z =
      (q.im - o.im) * (z.re ^ 2 + z.im ^ 2) +
      2 * (o.im * q.re - q.im * o.re) * z.re +
      (q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2)) := by
  dsimp only [distancePolynomial]
  ring

theorem dist_le_iff_distancePolynomial_nonpos (o q z : ℍ) :
    dist z o ≤ dist z q ↔ distancePolynomial o q z ≤ 0 := by
  have hc : Real.cosh (dist z o) ≤ Real.cosh (dist z q) ↔ dist z o ≤ dist z q := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  rw [← hc, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist',
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he₁ : ((z.re - o.re) ^ 2 + z.im ^ 2 + o.im ^ 2) * (2 * z.im * q.im) =
      (2 * z.im) * (q.im * ((z.re - o.re) ^ 2 + z.im ^ 2 + o.im ^ 2)) := by ring
  have he₂ : ((z.re - q.re) ^ 2 + z.im ^ 2 + q.im ^ 2) * (2 * z.im * o.im) =
      (2 * z.im) * (o.im * ((z.re - q.re) ^ 2 + z.im ^ 2 + q.im ^ 2)) := by ring
  rw [he₁, he₂, mul_le_mul_iff_right₀ (by positivity : 0 < 2 * z.im)]
  exact sub_nonpos.symm

theorem distancePolynomial_eq_zero_of_dist_eq (o q z : ℍ) (h : dist z o = dist z q) :
    distancePolynomial o q z = 0 := by
  have h₁ := (dist_le_iff_distancePolynomial_nonpos o q z).mp h.le
  have h₂ := (dist_le_iff_distancePolynomial_nonpos q o z).mp h.ge
  dsimp only [distancePolynomial] at *
  linarith

/-- A genuine hyperbolic distance half-plane has strictly closer interior
points when its two centers differ. This uses the actual cosh formula and
Fermat's theorem on real horizontal/vertical curves, without a bisector axiom. -/
theorem interior_distance_le_strict (o q z : ℍ) (hne : o ≠ q)
    (hz : z ∈ interior {w : ℍ | dist w o ≤ dist w q}) : dist z o < dist z q := by
  have hmem : z ∈ {w : ℍ | dist w o ≤ dist w q} := interior_subset hz
  have hle : dist z o ≤ dist z q := hmem
  by_contra hlt
  have heq : dist z o = dist z q := le_antisymm hle (le_of_not_gt hlt)
  have hzero := distancePolynomial_eq_zero_of_dist_eq o q z heq
  have hmax : IsLocalMax (distancePolynomial o q) z := by
    change ∀ᶠ w in 𝓝 z, distancePolynomial o q w ≤ distancePolynomial o q z
    filter_upwards [mem_interior_iff_mem_nhds.mp hz] with w hw
    rw [hzero]
    exact (dist_le_iff_distancePolynomial_nonpos o q w).mp hw
  let vcurve : ℝ → ℍ := fun t => ⟨⟨z.re, z.im * Real.exp t⟩,
    mul_pos z.im_pos (Real.exp_pos t)⟩
  have hv0 : vcurve 0 = z := by apply UpperHalfPlane.ext_re_im <;> simp [vcurve]
  have hvc : Continuous vcurve := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (⟨z.re, z.im * Real.exp t⟩ : ℂ))
    have hc : Continuous (fun t : ℝ => (z.re : ℂ) +
        (((z.im * Real.exp t : ℝ) : ℂ) * Complex.I)) := by fun_prop
    convert hc using 1
    funext t
    exact (Complex.re_add_im (⟨z.re, z.im * Real.exp t⟩ : ℂ)).symm
  have hvm : IsLocalMax (fun t => distancePolynomial o q (vcurve t)) 0 := by
    have hm := hmax
    rw [← hv0] at hm
    exact hm.comp_continuous hvc.continuousAt
  have hy : HasDerivAt (fun t : ℝ => z.im * Real.exp t) z.im 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul z.im
  have hvd : HasDerivAt (fun t : ℝ => distancePolynomial o q (vcurve t))
      (2 * (q.im - o.im) * z.im ^ 2) 0 := by
    convert (((hy.pow 2).const_add (z.re ^ 2)).const_mul (q.im - o.im)).add_const
      (2 * (o.im * q.re - q.im * o.re) * z.re) |>.add_const
      (q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2)) using 1
    · funext t
      rw [distancePolynomial_expand]
      rfl
    · simp only [Real.exp_zero]
      ring
  have hvz := hvm.hasDerivAt_eq_zero hvd
  have hA : q.im = o.im := by
    have hp := (mul_eq_zero.mp hvz).resolve_right (pow_ne_zero 2 z.im_pos.ne')
    linarith
  let hcurve : ℝ → ℍ := fun t => ⟨⟨z.re + t, z.im⟩, z.im_pos⟩
  have hh0 : hcurve 0 = z := by apply UpperHalfPlane.ext_re_im <;> simp [hcurve]
  have hhc : Continuous hcurve := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (⟨z.re + t, z.im⟩ : ℂ))
    have hc : Continuous (fun t : ℝ => ((z.re + t : ℝ) : ℂ) +
        (z.im : ℂ) * Complex.I) := by fun_prop
    convert hc using 1
    funext t
    exact (Complex.re_add_im (⟨z.re + t, z.im⟩ : ℂ)).symm
  have hhm : IsLocalMax (fun t => distancePolynomial o q (hcurve t)) 0 := by
    have hm := hmax
    rw [← hh0] at hm
    exact hm.comp_continuous hhc.continuousAt
  have hhd : HasDerivAt (fun t : ℝ => distancePolynomial o q (hcurve t))
      (2 * (o.im * q.re - q.im * o.re)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add z.re).const_mul
      (2 * (o.im * q.re - q.im * o.re))).add_const
      (q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2)) using 1
    · funext t
      rw [distancePolynomial_expand, hA]
      simp only [hcurve, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, sub_self, zero_mul,
        zero_add, id_eq]
    · simp
  have hvx := hhm.hasDerivAt_eq_zero hhd
  have hB : o.re = q.re := by rw [hA] at hvx; nlinarith [o.im_pos]
  exact hne (UpperHalfPlane.ext_re_im hB hA.symm)

theorem interiors_translates_disjoint (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (o : ℍ) :
    Pairwise (fun γ δ : Γ =>
      Disjoint (interior (γ • dirichletCell Γ o)) (interior (δ • dirichletCell Γ o))) := by
  intro γ δ hγδ
  rw [← dirichletCell_smul, ← dirichletCell_smul]
  apply disjoint_left.mpr
  intro z hγ hδ
  have hc : γ • o ≠ δ • o := fun he => hγδ (IsCancelSMul.right_cancel γ δ o he)
  have hs : dirichletCell Γ (γ • o) ⊆ {w : ℍ | dist w (γ • o) ≤ dist w (δ • o)} := by
    intro w hw
    change dist w (γ • o) ≤ dist w (δ • o)
    simpa only [mul_smul, inv_smul_smul] using hw (δ * γ⁻¹)
  have hstrict := interior_distance_le_strict (γ • o) (δ • o) z hc (interior_mono hs hγ)
  have hback := (interior_subset hδ) (γ * δ⁻¹)
  simp only [mul_smul, inv_smul_smul] at hback
  exact not_lt_of_ge hback hstrict

end WP.Geometry.HyperbolicDirichlet
