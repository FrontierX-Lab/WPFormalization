import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingGlobalFlat

/-! Support of the two logarithmic cuts in the three original parameter charts,
using the original homogeneous conic and its actual projective primes. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.OriginalMarkedLogExt

open AlgebraicGeometry ProjectiveSmoothing
open scoped WP.Geometry.ProjectiveSmoothing

variable (K : Type) [Field K]

private abbrev parameter : CoordinateRing K :=
  algebraMap (Base K) (CoordinateRing K) Polynomial.X

private abbrev variableX : CoordinateRing K := variableClass K 0
private abbrev variableY : CoordinateRing K := variableClass K 1
private abbrev variableZ : CoordinateRing K := variableClass K 2

private abbrev logarithmicA : CoordinateRing K :=
  variableX K + variableY K - (parameter K + 1) * variableZ K
private abbrev logarithmicB : CoordinateRing K :=
  variableX K - parameter K * variableZ K
private abbrev logarithmicC : CoordinateRing K :=
  variableX K - variableZ K

private abbrev idealAt (p : ProjectiveSpectrum (grading K)) := p.asHomogeneousIdeal.toIdeal

private theorem no_all_projective_coordinates (p : ProjectiveSpectrum (grading K))
    (hx : variableX K ∈ idealAt K p) (hy : variableY K ∈ idealAt K p)
    (hz : variableZ K ∈ idealAt K p) : False := by
  apply p.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (grading K)).toIdeal ≤ idealAt K p
  apply (irrelevant_le_variables K).trans
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- The original zero patch has only the original affine node in the support.
The two cut expressions in this patch are B and A−C. -/
theorem originalLogIntersection_zeroChart (p : ProjectiveSpectrum (grading K))
    (hBase : parameter K - 1 ∉ idealAt K p)
    (hb : logarithmicB K ∈ idealAt K p)
    (hac : logarithmicA K - logarithmicC K ∈ idealAt K p) :
    variableZ K ∉ idealAt K p ∧ parameter K ∈ idealAt K p ∧
      variableX K ∈ idealAt K p ∧ variableY K ∈ idealAt K p := by
  let I := idealAt K p
  let x := variableX K
  let y := variableY K
  let z := variableZ K
  let t := parameter K
  have hx : x - t * z ∈ I := hb
  have hy : y - t * z ∈ I := by
    have h : y - t * z = logarithmicA K - logarithmicC K := by
      change variableY K - parameter K * variableZ K = _
      change _ = variableX K + variableY K - (parameter K + 1) * variableZ K -
        (variableX K - variableZ K)
      ring
    rwa [h]
  have hz : z ∉ I := by
    intro hz
    have htz : t * z ∈ I := I.mul_mem_left t hz
    exact no_all_projective_coordinates K p
      (by simpa only [sub_add_cancel] using I.add_mem hx htz)
      (by simpa only [sub_add_cancel] using I.add_mem hy htz) hz
  have hProd : t * (1 - t) * (z * z) ∈ I := by
    have h := I.add_mem (I.mul_mem_right y hx) (I.mul_mem_left (t * z) hy)
    have he : (x - t * z) * y + t * z * (y - t * z) = t * (1 - t) * (z * z) := by
      calc
        _ = x * y - t ^ 2 * z ^ 2 := by ring
        _ = _ := by
          rw [show x * y = t * z ^ 2 from x_mul_y K]
          ring
    rwa [← he]
  have hone : 1 - t ∉ I := by
    intro h
    apply hBase
    simpa only [neg_sub] using I.neg_mem h
  have hzz : z * z ∉ I := fun h => (p.isPrime.mem_or_mem h).elim hz hz
  have ht : t ∈ I := by
    rcases p.isPrime.mem_or_mem hProd with h | h
    · exact (p.isPrime.mem_or_mem h).resolve_right hone
    · exact False.elim (hzz h)
  have htz : t * z ∈ I := I.mul_mem_right z ht
  exact ⟨hz, ht, by simpa only [sub_add_cancel] using I.add_mem hx htz,
    by simpa only [sub_add_cancel] using I.add_mem hy htz⟩

/-- The reciprocal patch uses C and A−B, and contributes no support. -/
theorem originalLogIntersection_reciprocalChart (p : ProjectiveSpectrum (grading K))
    (hBase : parameter K - 1 ∉ idealAt K p)
    (hc : logarithmicC K ∈ idealAt K p)
    (hab : logarithmicA K - logarithmicB K ∈ idealAt K p) : False := by
  let I := idealAt K p
  let x := variableX K
  let y := variableY K
  let z := variableZ K
  let t := parameter K
  have hx : x - z ∈ I := hc
  have hy : y - z ∈ I := by
    have h : y - z = logarithmicA K - logarithmicB K := by
      change variableY K - variableZ K = variableX K + variableY K -
        (parameter K + 1) * variableZ K - (variableX K - parameter K * variableZ K)
      ring
    rwa [h]
  have hProd : (t - 1) * (z * z) ∈ I := by
    have h := I.add_mem (I.mul_mem_right y hx) (I.mul_mem_left z hy)
    have he : (x - z) * y + z * (y - z) = (t - 1) * (z * z) := by
      calc
        _ = x * y - z ^ 2 := by ring
        _ = _ := by
          rw [show x * y = t * z ^ 2 from x_mul_y K]
          ring
    rwa [← he]
  have hzz := (p.isPrime.mem_or_mem hProd).resolve_left hBase
  have hz := (p.isPrime.mem_or_mem hzz).elim id id
  exact no_all_projective_coordinates K p
    (by simpa only [sub_add_cancel] using I.add_mem hx hz)
    (by simpa only [sub_add_cancel] using I.add_mem hy hz) hz

/-- The one-minus patch uses A and B−C, and contributes no support. -/
theorem originalLogIntersection_reflectedChart (p : ProjectiveSpectrum (grading K))
    (hBase : parameter K - 1 ∉ idealAt K p)
    (ha : logarithmicA K ∈ idealAt K p)
    (hbc : logarithmicB K - logarithmicC K ∈ idealAt K p) : False := by
  let I := idealAt K p
  let x := variableX K
  let y := variableY K
  let z := variableZ K
  let t := parameter K
  have hProd : (1 - t) * z ∈ I := by
    have h : (1 - t) * z = logarithmicB K - logarithmicC K := by
      change (1 - parameter K) * variableZ K =
        variableX K - parameter K * variableZ K - (variableX K - variableZ K)
      ring
    rwa [h]
  have hone : 1 - t ∉ I := by
    intro h
    apply hBase
    simpa only [neg_sub] using I.neg_mem h
  have hz := (p.isPrime.mem_or_mem hProd).resolve_left hone
  have hsum : x + y ∈ I := by
    have h : x + y - (t + 1) * z ∈ I := ha
    simpa only [sub_add_cancel] using I.add_mem h (I.mul_mem_left (t + 1) hz)
  have hxy : x * y ∈ I := by
    rw [show x * y = t * z ^ 2 from x_mul_y K, pow_two, ← mul_assoc]
    exact I.mul_mem_left (t * z) hz
  have hxx : x * x ∈ I := by
    have h : x * x = x * (x + y) - x * y := by ring
    rw [h]
    exact I.sub_mem (I.mul_mem_left x hsum) hxy
  have hx := (p.isPrime.mem_or_mem hxx).elim id id
  have hy : y ∈ I := by simpa only [add_sub_cancel_left] using I.sub_mem hsum hx
  exact no_all_projective_coordinates K p hx hy hz

end WP.Geometry.OriginalMarkedLogExt
