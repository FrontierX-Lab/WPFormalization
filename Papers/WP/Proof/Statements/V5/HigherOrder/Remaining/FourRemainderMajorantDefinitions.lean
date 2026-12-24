import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourCoefficientMajorantStatements

/-! The four literal error sequences of the polynomial hierarchy. The true
finite-genus remainder, including invalid degrees, is used in every raw
supremum. Finiteness, the linear system and the geometric bound are conclusions. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining
open WP WP.HigherOrder

/-- The true finite-genus profile remainder, without a degree-validity restriction. -/
def profileTrueRemainder (P : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) : ℝ :=
  profile P g d Y - ∑ j ∈ Finset.range L,
    profileCoefficient P Y d j/(complexity g d.length : ℝ)^j

def cuspTrueRemainder (P : PsiTheory) (g p : ℕ) (Y : ℝ) (L : ℕ) : ℝ :=
  cuspCorrection P g p Y - ∑ j ∈ Finset.range L,
    cuspCoefficient P Y p j/(complexity g p : ℝ)^j

def genusTrueRemainder (P : PsiTheory) (g p : ℕ) (Y : ℝ) (L : ℕ) : ℝ :=
  genusCorrection P g p Y - ∑ j ∈ Finset.range L,
    genusCoefficient P Y p j/(complexity g p : ℝ)^j

/-- Raw normalized error suprema on all stable real states. The constant term
of each error series is zero because the source error sequence starts at L=1. -/
def rawRemainderSup (P : PsiTheory) (M L : ℕ) (row : FourRow) : ℝ≥0∞ :=
  if L = 0 then 0 else match row with
  | .profile => ⨆ g : ℕ, ⨆ d : List ℕ, ⨆ (_ : 1 ≤ d.length),
      ⨆ (_ : Stable g d.length), ⨆ (_ : 1 ≤ complexity g d.length),
      ⨆ Y ∈ Icc (0 : ℝ) y₀,
      ENNReal.ofReal (|profileTrueRemainder P g d Y L| *
        (complexity g d.length : ℝ)^L/profileOrderWeight (M : ℝ) L d^(2*L))
  | .cusp => ⨆ g : ℕ, ⨆ p : ℕ, ⨆ (_ : 1 ≤ p), ⨆ (_ : Stable g p),
      ⨆ (_ : 1 ≤ complexity g p), ⨆ Y ∈ Icc (0 : ℝ) y₀,
      ENNReal.ofReal (|cuspTrueRemainder P g p Y L| *
        (complexity g p : ℝ)^L/scalarOrderWeight (M : ℝ) L p^(2*L))
  | .genus => ⨆ g : ℕ, ⨆ p : ℕ, ⨆ (_ : 2 ≤ p), ⨆ (_ : Stable g p),
      ⨆ (_ : 1 ≤ complexity g p), ⨆ Y ∈ Icc (0 : ℝ) y₀,
      ENNReal.ofReal (|genusTrueRemainder P g p Y L| *
        (complexity g p : ℝ)^L/scalarOrderWeight (M : ℝ) L p^(2*L))
  | .descent => ⨆ g : ℕ, ⨆ (_ : Stable g 1), ⨆ (_ : 1 ≤ complexity g 1),
      ⨆ Y ∈ Icc (0 : ℝ) y₀,
      ENNReal.ofReal (|genusTrueRemainder P g 1 Y L| *
        (complexity g 1 : ℝ)^L/scalarOrderWeight (M : ℝ) L 1^(2*L))

/-- Every real error coefficient is exactly its actual raw supremum; finiteness is explicit. -/
def RepresentsRemainderSup (P : PsiTheory) (M : ℕ) (a : FourSeries) : Prop :=
  ∀ row L, rawRemainderSup P M L row ≠ ⊤ ∧
    0 ≤ PowerSeries.coeff L (a row) ∧
    ENNReal.ofReal (PowerSeries.coeff L (a row)) = rawRemainderSup P M L row

/-- Known coefficients and uniformly bounded exact factors use the same C,B0,M
as the coefficient certificate. Inverse cusp control is restricted to the
source small-weight region. It is a conclusion, never an input interface field. -/
def ExactFactorControl (P : PsiTheory) (M : ℕ) (δ0 Cex : ℝ) : Prop :=
  1 ≤ Cex ∧
  (∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length →
    ∀ Y ∈ Icc (0 : ℝ) y₀, |profile P g d Y| ≤ Cex) ∧
  (∀ g p : ℕ, 1 ≤ p → Stable g p → 1 ≤ complexity g p →
    ∀ Y ∈ Icc (0 : ℝ) y₀, ∀ L : ℕ, 1 ≤ L →
    scalarOrderWeight (M : ℝ) L p^2/(complexity g p : ℝ) < δ0 →
      |cuspCorrection P g p Y| ≤ Cex ∧
      |(cuspCorrection P g p Y)⁻¹| ≤ Cex ∧ |genusCorrection P g p Y| ≤ Cex)

def knownCoefficientMajorant (C B0 : ℝ) : RSeries :=
  PowerSeries.C C*(1-PowerSeries.C B0*PowerSeries.X)⁻¹

def knownAndExactMajorant (Cex C B0 : ℝ) : RSeries :=
  PowerSeries.C Cex+knownCoefficientMajorant C B0

/-- The infinite source loss sums are exact finite coefficient formulas: their
loss monomial has order at least one, so r>n never contributes in degree n. -/
def weightedLossTail (V : RSeries) (b : ℝ) (first offset : ℕ) : RSeries :=
  PowerSeries.mk (fun n => ∑ r ∈ Finset.range (n+1),
    if first ≤ r then ((2*r+offset : ℕ) : ℝ)*
      PowerSeries.coeff n ((PowerSeries.C b*PowerSeries.X*V^2)^r) else 0)

def errorKernelE (V : RSeries) (b : ℝ) : RSeries :=
  PowerSeries.C b*formalExp b*(PowerSeries.X*V^2+weightedLossTail V b 2 1)

def errorKernelH (V : RSeries) (b : ℝ) : RSeries :=
  PowerSeries.C b*formalExp b*weightedLossTail V b 1 0

def errorKernelG (V : RSeries) (b : ℝ) : RSeries :=
  PowerSeries.C b*(formalExp b*V^3-PowerSeries.C (PowerSeries.constantCoeff V^3))

def errorForcing (V : RSeries) (b δ0 : ℝ) : RSeries :=
  PowerSeries.C b*V^3*formalExp b*((1-PowerSeries.C b*PowerSeries.X*V^2)⁻¹)^3+
    PowerSeries.C b*(1-PowerSeries.C δ0⁻¹*PowerSeries.X)⁻¹

def totalErrorSeries (a : FourSeries) : RSeries :=
  a .profile+a .cusp+a .genus+a .descent

def seriesLE (f g : RSeries) : Prop := ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g

/-- The literal FE-error-system, with its current-order stage terms retained. -/
def RemainderFourInequalities (a : FourSeries) (V : RSeries) (b δ0 : ℝ) : Prop :=
  seriesLE (a .profile) (errorForcing V b δ0+errorKernelE V b*totalErrorSeries a) ∧
  seriesLE (a .cusp) (errorForcing V b δ0+PowerSeries.C b*a .profile) ∧
  seriesLE (a .genus)
    (errorForcing V b δ0+PowerSeries.C b*a .profile+errorKernelH V b*totalErrorSeries a) ∧
  seriesLE (a .descent)
    (errorForcing V b δ0+PowerSeries.C b*(a .genus+a .cusp)+errorKernelG V b*totalErrorSeries a)

/-- The exact rational scalar solution selected after the triangular substitution. -/
def scalarErrorMajorant (V : RSeries) (b δ0 A0 : ℝ) : RSeries :=
  PowerSeries.C A0*errorForcing V b δ0*
    (1-PowerSeries.C A0*(errorKernelE V b+errorKernelH V b+errorKernelG V b))⁻¹

def SeriesAnalyticNearZero (f : RSeries) : Prop :=
  ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℝ (seriesValue f) (Metric.ball 0 r) ∧
    ∀ t : ℝ, |t| < r → Summable (fun j : ℕ => PowerSeries.coeff j f*t^j)

end WP.V5.Task2.HigherOrder.Remaining
