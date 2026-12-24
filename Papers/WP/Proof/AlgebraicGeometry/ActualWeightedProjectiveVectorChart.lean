import Papers.WP.Proof.AlgebraicGeometry.ActualProjEvaluatedChart
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Localization.Away.Basic

/-! An actual point of a weighted projective chart reads out its coordinate ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S] (d : ℕ)

private abbrev G := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance : GradedAlgebra (G (R := R) (ι := ι) d) := weightedGradedAlgebra _ _
local notation "W" => G (R := R) (ι := ι) d
private abbrev x (i : ι) : MvPolynomial ι R := X i

private theorem x_mem (i : ι) : x (R := R) i ∈ W d :=
  isWeightedHomogeneous_X R (fun _ : ι => d) i

/-- Evaluation on the literal homogeneous chart whose denominator evaluates to a unit. -/
def actualWeightedProjectiveChartEvaluation (v : ι → S) (r : MvPolynomial ι R)
    (hr : IsUnit (aeval v r)) : Away W r →+* S :=
  actualProjChartEvaluation (H := W) (aeval v).toRingHom r hr

set_option maxHeartbeats 750000 in
-- Keep the polynomial evaluation and its homogeneous chart ring fixed in the generic lemma.
/-- A positive power of the original chart denominator gives its literal powered value. -/
theorem actualWeightedProjectiveChartEvaluation_ratio_pow (v : ι → S)
    {r z : MvPolynomial ι R} {e : ℕ} (hr : IsUnit (aeval v r)) (hd : r ∈ W e)
    (k : ℕ) (hz : z ∈ W (k • e)) :
    actualWeightedProjectiveChartEvaluation d v r hr
      (Away.mk W hd k z hz) * (aeval v r) ^ k = aeval v z := by
  let f : MvPolynomial ι R →+* S := (aeval (R := R) v).toRingHom
  let U : Away W r →+* S := actualProjChartEvaluation (H := W) f r hr
  change U (Away.mk W hd k z hz) * f r ^ k = f z
  exact actualProjChartEvaluation_mk (B := MvPolynomial ι R) (L := S)
    (H := W) f (s := r) (z := z) (d := e) hr hd k hz

/-- The original quotient of two equal-weight chart polynomials reads as the
actual numerator divided by the actual unit denominator. -/
theorem actualWeightedProjectiveChartEvaluation_ratio (v : ι → S)
    {r z : MvPolynomial ι R} (hr : IsUnit (aeval v r)) (hd : r ∈ W d) (hz : z ∈ W d) :
    actualWeightedProjectiveChartEvaluation d v r hr
      (Away.mk W hd 1 z (by simpa only [one_nsmul] using hz)) * aeval v r = aeval v z := by
  simpa only [pow_one] using actualWeightedProjectiveChartEvaluation_ratio_pow d v (z := z)
    hr hd 1 (by simpa only [one_nsmul] using hz)

/-- The actual Spec-valued point of the specified projective chart. -/
def actualWeightedProjectiveChartPoint (v : ι → S) {r : MvPolynomial ι R} {e : ℕ}
    (hr : IsUnit (aeval v r)) (hd : r ∈ W e) (hd₀ : 0 < e) :
    Spec (CommRingCat.of S) ⟶ Proj W :=
  actualProjEvaluatedChartPoint (H := W) (aeval v).toRingHom hr hd hd₀

/-- Equality of actual projective points at the same coordinate chart
forces the literal homogeneous cross-product equations on their coordinates. -/
theorem actualWeightedProjectiveChartPoint_cross (v w : ι → S) (i : ι)
    (hv : IsUnit (aeval v (x (R := R) i))) (hw : IsUnit (aeval w (x (R := R) i)))
    (hd : 0 < d)
    (h : actualWeightedProjectiveChartPoint d v hv (x_mem d i) hd =
      actualWeightedProjectiveChartPoint d w hw (x_mem d i) hd) (j : ι) :
    v j * w i = w j * v i := by
  let r := x (R := R) i
  let z := x (R := R) j
  let q := Away.mk W (x_mem d i) 1 z (by simpa only [one_nsmul] using x_mem d j)
  have hHom : actualWeightedProjectiveChartEvaluation d v r hv =
      actualWeightedProjectiveChartEvaluation d w r hw := by
    have he : CommRingCat.ofHom (actualWeightedProjectiveChartEvaluation d v r hv) =
        CommRingCat.ofHom (actualWeightedProjectiveChartEvaluation d w r hw) :=
      Spec.map_injective ((cancel_mono (Proj.awayι W r (x_mem d i) hd)).mp h)
    exact congrArg CommRingCat.Hom.hom he
  have hVal := congrArg (fun f : Away W r →+* S => f q) hHom
  have hV := actualWeightedProjectiveChartEvaluation_ratio d v hv (x_mem d i) (x_mem d j)
  have hW := actualWeightedProjectiveChartEvaluation_ratio d w hw (x_mem d i) (x_mem d j)
  simp only [x, aeval_X] at hV hW
  calc
    v j * w i = (actualWeightedProjectiveChartEvaluation d v r hv q * v i) * w i := by rw [hV]
    _ = (actualWeightedProjectiveChartEvaluation d w r hw q * w i) * v i := by
      rw [hVal]
      ac_rfl
    _ = w j * v i := by rw [hW]

/-- The literal weighted chart point sees the same polynomial substitution
as the original Proj functor. -/
theorem actualWeightedProjectiveChartPoint_comp_map (f : W →+*ᵍ W)
    (hf : HomogeneousIdeal.irrelevant W ≤ (HomogeneousIdeal.irrelevant W).map f)
    (v v' : ι → S) (hEval : ∀ p, aeval v' p = aeval v (f p))
    {r : MvPolynomial ι R} {e : ℕ} (hr : r ∈ W e) (he : 0 < e)
    (hUnit : IsUnit (aeval v (f r))) (hUnit' : IsUnit (aeval v' r)) :
    actualWeightedProjectiveChartPoint d v hUnit (f.map_mem hr) he ≫ Proj.map f hf =
      actualWeightedProjectiveChartPoint d v' hUnit' hr he := by
  have hb : (aeval v).toRingHom.comp f.toRingHom = (aeval v').toRingHom := by
    apply RingHom.ext
    intro p
    exact (hEval p).symm
  have h := actualProjEvaluatedChartPoint_comp_readout (aeval v).toRingHom
    f (Proj.map f hf) (actualProjChartReadout_map f hf) hUnit hr he
  have transfer {a b : MvPolynomial ι R →+* S} (hh : a = b)
      (ha : IsUnit (a r)) (hb' : IsUnit (b r)) :
      actualProjEvaluatedChartPoint (H := W) a ha hr he =
        actualProjEvaluatedChartPoint (H := W) b hb' hr he := by
    subst b
    rfl
  exact h.trans (transfer hb _ _)

/-- The actual variable chart point also applies an arbitrary test-ring map
to all its variable values under precomposition. -/
theorem actualWeightedProjectiveChartPoint_precomp {T : Type} [CommRing T] [Algebra R T]
    (k : S →ₐ[R] T) (v : ι → S) (i : ι) (hi : IsUnit (v i)) (hd : 0 < d) :
    Spec.map (CommRingCat.ofHom k.toRingHom) ≫
      actualWeightedProjectiveChartPoint (R := R) d v
        (show IsUnit (aeval v (X i)) by rwa [aeval_X]) (x_mem d i) hd =
      actualWeightedProjectiveChartPoint (R := R) d (fun j => k (v j))
        (show IsUnit (aeval (fun j => k (v j)) (X i)) by
          rw [aeval_X]
          exact hi.map k) (x_mem d i) hd := by
  have hU : IsUnit (aeval (R := R) v (X i)) := by rwa [aeval_X]
  have hComp := actualProjEvaluatedChartPoint_precomp_Spec (H := W)
    (aeval (R := R) v).toRingHom k.toRingHom hU (x_mem d i) hd
  have h : k.toRingHom.comp (aeval (R := R) v).toRingHom =
      (aeval (R := R) (fun j => k (v j))).toRingHom :=
    congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval v k)
  have transfer {a b : MvPolynomial ι R →+* T} (hh : a = b)
      (ha : IsUnit (a (X i))) (hb : IsUnit (b (X i))) :
      actualProjEvaluatedChartPoint (H := W) a ha (x_mem d i) hd =
        actualProjEvaluatedChartPoint (H := W) b hb (x_mem d i) hd := by
    subst b
    rfl
  exact hComp.trans (transfer h _ _)

end WP.AlgebraicGeometry.MarkedCurves
