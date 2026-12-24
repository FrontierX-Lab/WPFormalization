import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualResponse.ExtensionLaws
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.ActualResponse
open WP.External CriticalCountProof CriticalMeanProof CriticalMeanSource Set MeasureTheory

private theorem aboveOne_band_compact (r a:ℝ) (hr:1<r) :
    IsCompact {x:AboveOne|r≤x.val ∧ x.val≤a} := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' {x:AboveOne|r≤x.val ∧ x.val≤a}=Icc r a := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,hr.trans_le hx.1⟩,hx,rfl⟩
  rw [he]
  exact isCompact_Icc

/-- The upper cutoff piece is bounded by an actual finite LOCAL exceptional
mass, independently of polynomial degree. No mass near1 is assumed finite. -/
theorem actual_cutoff_measure_bound {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P} {H:HyperbolicCurveGeometry.{u,v,w} G}
    {A:HuangCarrierGeometry G H} {b:HuangBump}
    (E:ActualWeightedExtension G H A b) (n:ℕ)
    (μ:Measure AboveOne) [IsLocallyFiniteMeasure μ]
    (hsupp:μ {x|huangMultiplierA b<x.val}=0)
    (hrep:∀ ξ:ℝ→ℝ,ExceptionalTest ξ →
      Integrable (fun x:AboveOne=>x.val*ξ x.val) μ ∧
        E.functional n ξ=∫ x:AboveOne,x.val*ξ x.val ∂μ)
    (r:ℝ) (hr:1<r) (χ:ℝ→ℝ) (hχ:ExceptionalTest χ)
    (hχbound:∀x,0≤χ x ∧ χ x≤1) (hχzero:∀x,x≤r → χ x=0)
    (p:Polynomial ℝ)
    (hp:∀x∈Icc 0 (huangMultiplierA b),0≤x*p.eval x ∧ x*p.eval x≤1) :
    |E.functional n (fun x=>χ x*p.eval x)|≤
      (μ {x:AboveOne|r≤x.val ∧ x.val≤huangMultiplierA b}).toReal := by
  classical
  let K:Set AboveOne := {x|r≤x.val ∧ x.val≤huangMultiplierA b}
  have hK : IsCompact K := aboveOne_band_compact r (huangMultiplierA b) hr
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKf : μ K≠⊤ := hK.measure_lt_top.ne
  have hpcont : ContDiff ℝ (⊤:ℕ∞) (fun x=>p.eval x) := by
    simpa using p.contDiff_aeval (𝕜:=ℝ) (⊤:ℕ∞)
  have hξ : ExceptionalTest (fun x=>χ x*p.eval x) := by
    refine ⟨hχ.1.mul hpcont,hχ.2.1.mul_right,?_⟩
    exact tsupport_mul_subset_left.trans hχ.2.2
  obtain ⟨hi,hvalue⟩ := hrep _ hξ
  have ha : ∀ᵐ x:AboveOne ∂μ,x.val≤huangMultiplierA b := by
    rw [ae_iff]
    simpa only [not_le] using hsupp
  have hdom : ∀ᵐ x:AboveOne ∂μ,
      |x.val*(χ x.val*p.eval x.val)|≤K.indicator (fun _=>1) x := by
    filter_upwards [ha] with x hxa
    by_cases hrx:r≤x.val
    · have hxK : x∈K := ⟨hrx,hxa⟩
      rw [Set.indicator_of_mem hxK]
      have hpp := hp x.val ⟨(by linarith [x.property]),hxa⟩
      have hbb := hχbound x.val
      have he : x.val*(χ x.val*p.eval x.val)=χ x.val*(x.val*p.eval x.val) := by ring
      rw [he,abs_of_nonneg (mul_nonneg hbb.1 hpp.1)]
      nlinarith
    · have hz := hχzero x.val (le_of_lt (lt_of_not_ge hrx))
      have hxK : x∉K := fun h=>hrx h.1
      simp only [hz,zero_mul,mul_zero,abs_zero,Set.indicator_of_notMem hxK]
      exact le_rfl
  have hiK : Integrable (K.indicator (fun _:AboveOne=>(1:ℝ))) μ :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hKf)
  rw [hvalue]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae hi.abs hiK hdom).trans_eq (integral_indicator_one hKm))

end WP.V5.Spectral.ActualResponse
