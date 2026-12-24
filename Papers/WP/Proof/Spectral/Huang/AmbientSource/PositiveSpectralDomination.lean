import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! A signed polynomial compression is dominated by the actual nonnegative
base spectral density. This uses only the integral of the base density. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open Set MeasureTheory Filter

/-- Borel representatives on the discrete spectrum and on each continuous
line give the jointly measurable squared spectral density of one cutoff. -/
theorem squared_spectral_density_measurable {δ Z : Type*}
    [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ] [MeasurableSpace Z]
    (n : ℕ) (f : δ → Z → ℂ) (E : Fin n → ℝ → Z → ℂ) (K : Set Z)
    (hK : MeasurableSet K) (hf : ∀ j, Measurable (f j))
    (hE : ∀ j, Measurable (Function.uncurry (E j))) :
    Measurable (fun z : (δ ⊕ (Fin n × ℝ)) × Z => K.indicator
      (fun x => Complex.normSq (Sum.elim (fun j => f j x) (fun r => E r.1 r.2 x) z.1)) z.2) := by
  let e := MeasurableEquiv.sumProdDistrib δ (Fin n × ℝ) Z
  let L := fun z : δ × Z => f z.1 z.2
  let R := fun z : (Fin n × ℝ) × Z => E z.1.1 z.1.2 z.2
  have hL : Measurable L := measurable_from_prod_countable_right hf
  have hR : Measurable R := by
    let proj := fun z : (Fin n × ℝ) × Z => (z.1.1,(z.1.2,z.2))
    have hp : Measurable proj := (measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd)
    let E' := fun q : Fin n × (ℝ × Z) => E q.1 q.2.1 q.2.2
    have h := measurable_from_prod_countable_right (f := E') hE
    exact h.comp hp
  let g := fun z : (δ ⊕ (Fin n × ℝ)) × Z =>
    Sum.elim (fun j => f j z.2) (fun r => E r.1 r.2 z.2) z.1
  have hg : Measurable g := by
    have he : g = (Sum.elim L R) ∘ e := by
      funext z
      rcases z with ⟨t,x⟩
      cases t <;> rfl
    rw [he]
    exact (hL.sumElim hR).comp e.measurable
  change Measurable ((Prod.snd ⁻¹' K).indicator (fun z => Complex.normSq (g z)))
  simp only [Complex.normSq_eq_norm_sq]
  exact (hg.norm.pow_const 2).indicator (measurable_snd hK)

/-- Uniform boundedness of the positive local spectral integral on the
physical cut suffices for joint integrability of all dominated weights. -/
theorem integrable_product_of_positive_spectral_dominance {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (ν : Measure Ω) (μ : Measure X)
    [SFinite ν] [IsFiniteMeasure μ]
    (base weight : Ω → ℝ) (density : Ω → X → ℝ)
    (hBase : Measurable base) (hWeight : Measurable weight)
    (hDensity : Measurable (Function.uncurry density))
    (hPos : ∀ t, 0 ≤ base t) (hd : ∀ t x, 0 ≤ density t x)
    (C M : ℝ) (hDom : ∀ t, |weight t| ≤ C*base t)
    (hLocal : ∀ x, Integrable (fun t => base t*density t x) ν ∧
      (∫ t, base t*density t x ∂ν) ≤ M) :
    Integrable (fun z : Ω × X => weight z.1*density z.1 z.2) (ν.prod μ) := by
  let F := fun z : Ω × X => base z.1*density z.1 z.2
  have hF : Measurable F := (hBase.comp measurable_fst).mul hDensity
  have hFPos (z : Ω × X) : 0 ≤ F z := mul_nonneg (hPos _) (hd _ _)
  have hFInt : Integrable F (ν.prod μ) := by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun x => (hLocal x).1),?_⟩
    have hEq : (fun x : X => ∫ t, ‖F (t,x)‖ ∂ν) = fun x => ∫ t, F (t,x) ∂ν := by
      funext x
      apply integral_congr_ae
      exact ae_of_all _ fun t => Real.norm_of_nonneg (hFPos (t,x))
    rw [hEq]
    exact (integrable_const M).mono' hF.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun t => hFPos (t,x)))]; exact (hLocal x).2)
  have hW : Measurable (fun z : Ω × X => weight z.1*density z.1 z.2) :=
    (hWeight.comp measurable_fst).mul hDensity
  apply (hFInt.const_mul C).mono' hW.aestronglyMeasurable
  apply ae_of_all
  intro z
  change |weight z.1*density z.1 z.2| ≤ C*(base z.1*density z.1 z.2)
  rw [abs_mul,abs_of_nonneg (hd _ _),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hDom _) (hd _ _)

end WP.V5.AmbientSpectral
