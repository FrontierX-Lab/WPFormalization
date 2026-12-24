import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.WaistProduct
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A primitive on a right half-plane with a fixed starting point.
Using the same line segment for every waist preserves joint continuity. -/

noncomputable section
namespace WP.V5.Spectral.SchulzeExact
open Set Filter MeasureTheory WP.V5.Spectral.ModelZeta
open scoped _root_.Topology NNReal
open AffineMap (lineMap)

/-- The common-basepoint segment integral of a family of logarithmic derivatives. -/
def segmentPrimitive (b : ℂ) (L : ℝ≥0 → ℂ → ℂ) (s : ℝ≥0) (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..1, (z - b) * L s (lineMap b z t)

@[simp]
theorem segmentPrimitive_self (b : ℂ) (L : ℝ≥0 → ℂ → ℂ) (s : ℝ≥0) :
    segmentPrimitive b L s b = 0 := by
  simp [segmentPrimitive]

theorem segmentPrimitive_joint_continuous (c : ℝ) (b : ℂ) (hb : b ∈ rightHalfPlane c)
    (L : ℝ≥0 → ℂ → ℂ)
    (hL : ContinuousOn (fun p : ℝ≥0 × ℂ => L p.1 p.2) {p | p.2 ∈ rightHalfPlane c}) :
    ContinuousOn (fun p : ℝ≥0 × ℂ => segmentPrimitive b L p.1 p.2)
      {p | p.2 ∈ rightHalfPlane c} := by
  let D : Set (ℝ≥0 × ℂ) := {p | p.2 ∈ rightHalfPlane c}
  have hLc : Continuous (fun p : D => L p.val.1 p.val.2) :=
    continuousOn_iff_continuous_domRestrict.mp hL
  let τ (t : ℝ) := (projIcc 0 1 zero_le_one t : ℝ)
  have hτ : Continuous τ := continuous_subtype_val.comp (continuous_projIcc ..)
  let f (p : D) (t : ℝ) := (p.val.2 - b) * L p.val.1 (lineMap b p.val.2 (τ t))
  let y (p : D × ℝ) : D :=
    ⟨(p.1.val.1, lineMap b p.1.val.2 (τ p.2)),
      (convex_halfSpace_re_gt c).lineMap_mem hb p.1.property
        (projIcc _ _ _ _).property⟩
  have hy : Continuous y := by
    apply Continuous.subtype_mk
    have hy1 : Continuous (fun p : D × ℝ => p.1.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hy2 : Continuous (fun p : D × ℝ => p.1.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    exact hy1.prodMk (by
      have hτ' := hτ.comp (continuous_snd : Continuous (Prod.snd : D × ℝ → ℝ))
      simp only [AffineMap.lineMap_apply]
      fun_prop)
  have hf : Continuous (Function.uncurry f) :=
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const).mul
      (hLc.comp hy)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf 0 1).congr
  intro p
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have he : τ t = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  simp only [f,he]

theorem segmentPrimitive_hasDerivAt (c : ℝ) (b : ℂ) (hb : b ∈ rightHalfPlane c)
    (L : ℝ≥0 → ℂ → ℂ) (s : ℝ≥0)
    (hL : DifferentiableOn ℂ (L s) (rightHalfPlane c)) {z : ℂ} (hz : z ∈ rightHalfPlane c) :
    HasDerivAt (segmentPrimitive b L s) (L s z) z := by
  let T := ContinuousLinearMap.smulRightL ℂ ℂ ℂ 1
  let A := (ContinuousLinearMap.restrictScalarsL ℂ ℂ ℂ ℝ ℝ).comp (T.restrictScalars ℝ)
  let ω (u : ℂ) := (T (L s u)).restrictScalars ℝ
  let dω (u : ℂ) :=
    A ∘L
      (fderiv ℂ (L s) u).restrictScalars ℝ
  have hdω (u : ℂ) (hu : u ∈ rightHalfPlane c) :
      HasFDerivWithinAt ω (dω u) (rightHalfPlane c) u := by
    have hd := (hL u hu).differentiableAt ((rightHalfPlane_isOpen c).mem_nhds hu)
    exact (A)
      |>.hasFDerivAt.comp_hasFDerivWithinAt u (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hSym (u : ℂ) (_hu : u ∈ rightHalfPlane c) (v w : ℂ) :
      dω u v w = dω u w v := by
    dsimp [dω,A,T]
    have hlinear (a : ℂ) : fderiv ℂ (L s) u a = a * fderiv ℂ (L s) u 1 := by
      simpa only [smul_eq_mul, mul_one] using
        ((fderiv ℂ (L s) u).map_smul a (1 : ℂ))
    rw [hlinear v,hlinear w]
    change w * (v * _) = v * (w * _)
    ring
  have h := (convex_halfSpace_re_gt c).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    hdω (fun u hu v _ w _ => hSym u hu v w) hb hz
  have he : (fun z => ∫ᶜ u in Path.segment b z, ω u) = segmentPrimitive b L s := by
    funext z
    rw [curveIntegral_segment,segmentPrimitive]
    rfl
  rw [he] at h
  have hd := h.hasFDerivAt ((rightHalfPlane_isOpen c).mem_nhds hz)
  have hder := (hasFDerivAt_of_restrictScalars ℝ hd (f' := T (L s z)) rfl).hasDerivAt
  change HasDerivAt (segmentPrimitive b L s) (1 * L s z) z at hder
  simpa only [one_mul] using hder

end WP.V5.Spectral.SchulzeExact
