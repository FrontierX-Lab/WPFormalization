import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiOrbit
import Papers.WP.Proof.Geometry.HyperbolicAxis

/-! Analyticity of the squared trace from four successive disc samples. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open scoped MatrixGroups UpperHalfPlane

theorem cayley_orbit (A T : SL(2, ℝ)) (w : ℍ) :
    detects ((↑(Matrix.trace A.val) : ℂ) ^ 2)
      (cayley (T • w)) (cayley (T • A • w)) (cayley (T • A • A • w))
      (cayley (T • A • A • A • w)) := by
  have h := orbit (T * A * T⁻¹) (T • w)
  rw [WP.Geometry.HyperbolicModel.Axial.trace_conjugate] at h
  simp only [mul_smul, inv_smul_smul] at h
  exact detects_post h (fun z => (z - I) / (z + I)) (fun z => z + I) (2 * I)
    (fun a b ha hb => by field_simp; ring) (cayley_denominator_ne_zero _)
      (cayley_denominator_ne_zero _) (cayley_denominator_ne_zero _)
        (cayley_denominator_ne_zero _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem trace_differences (A : E → SL(2, ℝ)) (H : E → Fin 4 → ℂ) (s : E → ℂ)
    (hne : H x 1 ≠ H x 0 ∧ H x 3 ≠ H x 2) (hs : s x ≠ 0)
    (hd : ∀ i j, AnalyticAt ℝ (fun y => s y * (H y i - H y j)) x)
    (hm : ∀ᶠ y in 𝓝 x, ∃ (T : SL(2, ℝ)) (w : ℍ),
      ∀ i, H y i = cayley (T • (A y ^ i.val • w))) :
    AnalyticAt ℝ (fun y => Matrix.trace (A y).val ^ 2) x := by
  have hn := mul_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr hne.1))
    (mul_ne_zero hs (sub_ne_zero.mpr hne.2))
  let d := fun y => (s y * (H y 1 - H y 0)) * (s y * (H y 3 - H y 2))
  have hden : AnalyticAt ℝ d x := (hd 1 0).mul (hd 3 2)
  have ha := ((hd 2 0).mul (hd 3 1)).div hden hn
  apply ((reCLM.analyticAt _).comp ha).congr
  filter_upwards [hm, hden.continuousAt.eventually (eventually_ne_nhds hn)] with y hy hy'
  obtain ⟨T, w, he⟩ := hy
  have ho : detects ((↑(Matrix.trace (A y).val) : ℂ) ^ 2)
      (H y 0) (H y 1) (H y 2) (H y 3) := by
    rw [he, he, he, he]
    change detects _ (cayley (T • (A y ^ 0 • w))) (cayley (T • (A y ^ 1 • w)))
      (cayley (T • (A y ^ 2 • w))) (cayley (T • (A y ^ 3 • w)))
    simpa only [pow_succ, pow_zero, one_smul, mul_smul] using cayley_orbit (A y) T w
  have hratio : s y * (H y 2 - H y 0) * (s y * (H y 3 - H y 1)) / d y =
      (↑(Matrix.trace (A y).val) : ℂ) ^ 2 := by
    apply (div_eq_iff hy').mpr
    unfold d
    unfold detects at ho
    linear_combination s y ^ 2 * ho
  change (s y * (H y 2 - H y 0) * (s y * (H y 3 - H y 1)) / d y).re = _
  rw [hratio, ← ofReal_pow, ofReal_re]

end WP.Analysis.PlanarRegularity.Beltrami
