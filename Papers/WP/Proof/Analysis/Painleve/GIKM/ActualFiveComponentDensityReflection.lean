import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentBoundary
import Mathlib.MeasureTheory.Group.Measure

/-! Signed reflection of the original five square-integrable contour densities. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex MeasureTheory PainleveCauchyActual Set
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle

private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- Conjugating the actual value of a square-integrable scalar density. -/
def kapaevConjLp {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    Lp ℂ 2 μ :=
  Complex.conjLIE.isometry.lipschitz.compLp (by simp) f

theorem kapaevConjLp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    (kapaevConjLp f : X → ℂ) =ᵐ[μ] fun t => conj (f t) :=
  Complex.conjLIE.isometry.lipschitz.coeFn_compLp (by simp) f

/-- Conjugate a density after the literal measure-preserving parameter reflection. -/
def kapaevConjReindexLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → X}
    (hs : MeasurePreserving s μ μ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  kapaevConjLp (Lp.compMeasurePreserving s hs f)

theorem kapaevConjReindexLp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : X → X}
    (hs : MeasurePreserving s μ μ) (f : Lp ℂ 2 μ) :
    (kapaevConjReindexLp hs f : X → ℂ) =ᵐ[μ] fun t => conj (f (s t)) := by
  filter_upwards [kapaevConjLp_ae (Lp.compMeasurePreserving s hs f),
    Lp.coeFn_compMeasurePreserving f hs] with t h heq
  change kapaevConjLp (Lp.compMeasurePreserving s hs f) t = _
  exact h.trans (congrArg conj heq)

/-- The circle and saddle reverse orientation. Both exterior rays and the finite real segment
retain the outward orientation, so conjugation changes the sign of their additive jumps. -/
def kapaevFiveComponentReflectedDensity {ρ : ℝ} (f : KapaevFiveComponentDensity ρ) :
    KapaevFiveComponentDensity ρ :=
  (((kapaevConjReindexLp (Measure.measurePreserving_neg angularMeasure) f.1.1.1,
      -(kapaevConjLp f.1.1.2.2),
      -(kapaevConjLp f.1.1.2.1)),
    kapaevConjReindexLp (Measure.measurePreserving_neg (volume : Measure ℝ)) f.1.2),
  -(kapaevConjLp f.2))

theorem kapaevFiveComponentReflectedDensity_circle_ae {ρ : ℝ} (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentReflectedDensity f).1.1.1 =ᵐ[angularMeasure]
      fun θ => conj (f.1.1.1 (-θ)) :=
  kapaevConjReindexLp_ae (Measure.measurePreserving_neg angularMeasure) f.1.1.1

theorem kapaevFiveComponentReflectedDensity_saddle_ae {ρ : ℝ} (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentReflectedDensity f).1.2 =ᵐ[volume]
      fun q => conj (f.1.2 (-q)) :=
  kapaevConjReindexLp_ae (Measure.measurePreserving_neg (volume : Measure ℝ)) f.1.2

private theorem kapaevNegConjLp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) :
    (-(kapaevConjLp f) : Lp ℂ 2 μ) =ᵐ[μ] fun t => -conj (f t) := by
  filter_upwards [Lp.coeFn_neg (kapaevConjLp f), kapaevConjLp_ae f] with t hNeg hConj
  simpa only [Pi.neg_apply, hConj] using hNeg

theorem kapaevFiveComponentReflectedDensity_leftPositive_ae {ρ : ℝ}
    (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentReflectedDensity f).1.1.2.1 =ᵐ[rayMeasure]
      fun r => -conj (f.1.1.2.2 r) :=
  kapaevNegConjLp_ae f.1.1.2.2

theorem kapaevFiveComponentReflectedDensity_leftNegative_ae {ρ : ℝ}
    (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentReflectedDensity f).1.1.2.2 =ᵐ[rayMeasure]
      fun r => -conj (f.1.1.2.1 r) :=
  kapaevNegConjLp_ae f.1.1.2.1

theorem kapaevFiveComponentReflectedDensity_positive_ae {ρ : ℝ}
    (f : KapaevFiveComponentDensity ρ) :
    (kapaevFiveComponentReflectedDensity f).2 =ᵐ[kapaevPositiveAiryTailMeasure ρ]
      fun s => -conj (f.2 s) :=
  kapaevNegConjLp_ae f.2

end WP.Analysis.PainleveKapaevSaddleActual
