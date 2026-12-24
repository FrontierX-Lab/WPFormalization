import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEnergyCurvePoints

/-! The actual algebraic differential identity of CCH Proposition 11.
The polynomial, rho, and all numerical factors are the original ones.
A concrete local branch through either regular cubic point is constructed;
no period, cycle, or Picard--Fuchs equation for an abstract J is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeElliptic
open Complex Filter
open scoped Topology

def nativeRho (s : ℂ) : ℂ := 5 / (3 * s * (3 * s + 4))

def nativePFPolynomial (u s : ℂ) : ℂ :=
  (2 / 15 : ℂ) * (u * (2 - u) * (3 + u) ^ 2 + 6 * s * (1 + u))

def nativePFPolynomialU (u s : ℂ) : ℂ :=
  (2 / 15 : ℂ) * (18 + 6 * u - 12 * u ^ 2 - 4 * u ^ 3 + 6 * s)

lemma nativeCubic_hasDerivAt (u s : ℂ) :
    HasDerivAt (fun v => nativeCubic v s) (u ^ 2 + 2 * u) u := by
  have hh := (((hasDerivAt_id u).pow 3).div_const 3).add
    ((hasDerivAt_id u).pow 2) |>.add_const s
  convert hh using 1
  · rfl
  · norm_num

lemma nativePFPolynomial_hasDerivAt (u s : ℂ) :
    HasDerivAt (fun v => nativePFPolynomial v s) (nativePFPolynomialU u s) u := by
  have hi := hasDerivAt_id u
  have hbase := (((hi.mul ((hasDerivAt_const u 2).sub hi)).mul
    (((hasDerivAt_const u 3).add hi).pow 2)).add
      (((hasDerivAt_const u s).mul ((hasDerivAt_const u 1).add hi)).const_mul 6))
  have hh := hbase.const_mul (2 / 15 : ℂ)
  convert hh using 1
  · funext v
    simp only [nativePFPolynomial, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.pow_apply, id_eq]
    ring
  · dsimp only [nativePFPolynomialU, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.pow_apply, id_eq]
    norm_num
    ring

/-- Polynomial certificate for the exact differential, before any division
or branch selection. The original rho normalization is retained before integration. -/
theorem nativePF_polynomial_certificate (u s : ℂ) :
    nativePFPolynomialU u s * nativeCubic u s -
      nativePFPolynomial u s * (u ^ 2 + 2 * u) / 2 + (nativeCubic u s) ^ 2 =
        3 * s * (3 * s + 4) / 5 := by
  unfold nativePFPolynomialU nativePFPolynomial nativeCubic
  ring

lemma nativePF_tangent_identity (u s r dr : ℂ) (hs : s ≠ 0) (hs' : s ≠ -4 / 3)
    (hr : r ≠ 0) (hc : r ^ 2 = nativeCubic u s) (hd : 2 * r * dr = u ^ 2 + 2 * u) :
    nativeRho s * (nativePFPolynomialU u s * r - nativePFPolynomial u s * dr) / r ^ 2 =
      1 / r ^ 3 - nativeRho s * r := by
  have hd' : r * dr = (u ^ 2 + 2 * u) / 2 := by linear_combination hd / 2
  have hp : nativePFPolynomialU u s * nativeCubic u s -
      nativePFPolynomial u s * (u ^ 2 + 2 * u) / 2 =
        3 * s * (3 * s + 4) / 5 - (nativeCubic u s) ^ 2 := by
    linear_combination nativePF_polynomial_certificate u s
  have h3 : 3 * s + 4 ≠ 0 := by
    intro h
    apply hs'
    linear_combination h / 3
  calc
    _ = nativeRho s * (nativePFPolynomialU u s * r ^ 2 -
        nativePFPolynomial u s * (r * dr)) / r ^ 3 := by field_simp [hr]
    _ = nativeRho s * (nativePFPolynomialU u s * nativeCubic u s -
        nativePFPolynomial u s * (u ^ 2 + 2 * u) / 2) / r ^ 3 := by rw [hc, hd']; ring
    _ = nativeRho s * (3 * s * (3 * s + 4) / 5 - (nativeCubic u s) ^ 2) / r ^ 3 := by
      rw [hp]
    _ = 1 / r ^ 3 - nativeRho s * r := by
      rw [← hc]
      unfold nativeRho
      field_simp [hs, h3, hr]

/-- Genuine local differential identity on any analytic branch of the same
fixed cubic. Normal branch data are not period/PF assumptions. -/
theorem nativePF_branch_exact (s u : ℂ) (R : ℂ → ℂ) (hs : s ≠ 0)
    (hs' : s ≠ -4 / 3) (ha : AnalyticAt ℂ R u)
    (hc : ∀ᶠ v in 𝓝 u, R v ^ 2 = nativeCubic v s) (hr : R u ≠ 0) :
    HasDerivAt (fun v => nativeRho s * nativePFPolynomial v s / R v)
      (1 / R u ^ 3 - nativeRho s * R u) u := by
  have hR := ha.differentiableAt.hasDerivAt
  have hd : 2 * R u * deriv R u = u ^ 2 + 2 * u := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hR.pow 2).unique ((nativeCubic_hasDerivAt u s).congr_of_eventuallyEq hc)
  have hh := ((nativePFPolynomial_hasDerivAt u s).const_mul (nativeRho s)).div hR hr
  convert hh using 1
  calc
      _ = nativeRho s * (nativePFPolynomialU u s * R u -
          nativePFPolynomial u s * deriv R u) / R u ^ 2 :=
        (nativePF_tangent_identity u s (R u) (deriv R u) hs hs' hr hc.self_of_nhds hd).symm
      _ = _ := by ring

/-- A concrete branch through a prescribed nonzero cubic velocity. The sqrt
is used only near argument one; the prescribed sign is carried by r. -/
def nativeFiberRoot (s r v : ℂ) : ℂ := r * sqrt (nativeCubic v s / r ^ 2)

lemma nativeFiberRoot_square (s r v : ℂ) (hr : r ≠ 0) :
    nativeFiberRoot s r v ^ 2 = nativeCubic v s := by
  have hq (z : ℂ) : sqrt z ^ 2 = z :=
    Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)
  unfold nativeFiberRoot
  rw [mul_pow, hq]
  field_simp [hr]

lemma nativeFiberRoot_center (s u r : ℂ) (hc : r ^ 2 = nativeCubic u s) (hr : r ≠ 0) :
    nativeFiberRoot s r u = r := by
  unfold nativeFiberRoot
  rw [← hc, div_self (pow_ne_zero 2 hr), sqrt_one, mul_one]

lemma nativeFiberRoot_analytic (s u r : ℂ) (hc : r ^ 2 = nativeCubic u s) (hr : r ≠ 0) :
    AnalyticAt ℂ (nativeFiberRoot s r) u := by
  have hslit : nativeCubic u s / r ^ 2 ∈ slitPlane := by
    rw [← hc, div_self (pow_ne_zero 2 hr)]
    exact ofReal_mem_slitPlane.mpr (by norm_num : (0 : ℝ) < 1)
  have hf : AnalyticAt ℂ (fun v => nativeCubic v s / r ^ 2) u := by
    exact ((((analyticAt_id.pow 3).div_const (c := 3)).add
      (analyticAt_id.pow 2)).add analyticAt_const).div_const
  exact analyticAt_const.mul
    ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hslit).comp
      (f := fun v : ℂ => nativeCubic v s / r ^ 2) hf)

/-- Concrete original Prop11 identity on the constructed branch through an
actual cubic point. This proves no equation for an abstract or actual period J. -/
theorem nativeFiberRoot_PF_exact (s u r : ℂ) (hs : s ≠ 0) (hs' : s ≠ -4 / 3)
    (hc : r ^ 2 = nativeCubic u s) (hr : r ≠ 0) :
    HasDerivAt (fun v => nativeRho s * nativePFPolynomial v s / nativeFiberRoot s r v)
      (1 / r ^ 3 - nativeRho s * r) u := by
  have he := nativePF_branch_exact s u (nativeFiberRoot s r) hs hs'
    (nativeFiberRoot_analytic s u r hc hr)
    (Filter.Eventually.of_forall (fun v => nativeFiberRoot_square s r v hr))
    (by rwa [nativeFiberRoot_center s u r hc hr])
  simpa only [nativeFiberRoot_center s u r hc hr] using he

/-- The concrete fixed-fiber differential through the same actual native jet.
The only conditions are the normal nondegenerate-fiber and regular-branch ones. -/
theorem actualNativeEnergy_PF_point (side : WP.External.PainleveAnalytic.Side) (x : ℂ)
    (hs : PainleveNativeEnergy.actualNativeEnergy side x ≠ 0)
    (hs' : PainleveNativeEnergy.actualNativeEnergy side x ≠ -4 / 3)
    (hv : deriv (PainleveBorel.actualNativeSolution side) x ≠ 0) :
    let s := PainleveNativeEnergy.actualNativeEnergy side x
    let r := deriv (PainleveBorel.actualNativeSolution side) x
    HasDerivAt (fun v => nativeRho s * nativePFPolynomial v s / nativeFiberRoot s r v)
      (1 / r ^ 3 - nativeRho s * r) (PainleveBorel.actualNativeSolution side x) :=
  nativeFiberRoot_PF_exact _ _ _ hs hs' (PainleveNativeEnergy.nativeEnergy_curve _ _) hv

end WP.Analysis.PainleveNativeElliptic
