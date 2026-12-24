import Papers.WP.Proof.HigherOrder.V5ActualCanonicalG1
import Papers.WP.Proof.HigherOrder.V5ActualAbsoluteG1
import Papers.WP.Proof.HigherOrder.V5ActualFullMarkedG1
import Papers.WP.Proof.HigherOrder.V5ActualRecursiveG1Assembly
import Papers.WP.Proof.HigherOrder.V5ActualRecursiveGevreyOne
import Papers.WP.Proof.HigherOrder.V5MarkedCoefficientExtension
import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.External.WeilPeterssonGeometry

/-! Faithful v5 statement initialization. All paper quantities are the existing
canonical finite constructions. Temporary theorem admissions are explicit;
none of the new conclusions is an interface field or an extra hypothesis.
The numerical PsiTheory boundary and its unconstructed geometric realization
remain separate. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder
open WP WP.HigherOrder

/-- One actual analytic kernel neighborhood, selected from the proved common-input theorem. -/
def kernelReferenceDomain : Set ℂ :=
  Classical.choose WP.HigherOrder.ComplexCanonical.common_complex_canonical_inputs

/-- The genuine normalized first-root extension on that selected neighborhood. -/
def kernelReferenceRoot : ℂ → ℂ :=
  Classical.choose (Classical.choose_spec
    WP.HigherOrder.ComplexCanonical.common_complex_canonical_inputs)

/-- A genuine exponential kernel coefficient radius, not an unconstrained parameter. -/
def kernelReferenceRadius : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    WP.HigherOrder.ComplexCanonical.common_complex_canonical_inputs))

/-- A common complex neighborhood and single-factorial norm, as required by v5. -/
def GevreyOneExtensionPair (a L : ℕ → ℝ → ℝ) (C B : ℝ) : Prop :=
  ∃ (Ω : Set ℂ) (aC LC : ℕ → ℂ → ℂ), IsOpen Ω ∧
    (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
    (∀ j, AnalyticOnNhd ℂ (aC j) Ω ∧ AnalyticOnNhd ℂ (LC j) Ω) ∧
    (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ →
      aC j Y = (a j Y : ℂ) ∧ LC j Y = (L j Y : ℂ)) ∧
    (∀ j z, z ∈ Ω → ‖aC j z‖ + ‖LC j z‖ ≤ C * B^j * (j.factorial : ℝ))

/-- The extracted coefficient extension, with one domain for every order. -/
def GevreyOneExtension (a : ℕ → ℝ → ℝ) (C B : ℝ) : Prop :=
  ∃ (Ω : Set ℂ) (aC : ℕ → ℂ → ℂ), IsOpen Ω ∧
    (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
    (∀ j, AnalyticOnNhd ℂ (aC j) Ω) ∧
    (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → aC j Y = (a j Y : ℂ)) ∧
    (∀ j z, z ∈ Ω → ‖aC j z‖ ≤ C * B^j * (j.factorial : ℝ))

/-- The exact common-domain coefficient clause of the v5 exponential degree norm. -/
def RecursiveGevreyOneCoefficients (P : PsiTheory) (σ : ℝ)
    (Ω : Set ℂ) (C B : ℝ) (M : ℕ) : Prop :=
  IsOpen Ω ∧ Ω ⊆ kernelReferenceDomain ∧
  (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
  (∀ j d, 1 ≤ d.length →
    AnalyticOnNhd ℂ
      (fun z => WP.HigherOrder.ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j) Ω) ∧
  (∀ j p, 1 ≤ p →
    AnalyticOnNhd ℂ
      (fun z => WP.HigherOrder.ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j) Ω ∧
    AnalyticOnNhd ℂ
      (fun z => WP.HigherOrder.ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j) Ω) ∧
  (∀ j d, 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
    WP.HigherOrder.ComplexCanonical.profileCoefficient P kernelReferenceRoot Y d j =
      (WP.HigherOrder.profileCoefficient P Y d j : ℂ)) ∧
  (∀ j p, 1 ≤ p → ∀ Y ∈ Icc (0 : ℝ) y₀,
    WP.HigherOrder.ComplexCanonical.cuspCoefficient P kernelReferenceRoot Y p j =
      (WP.HigherOrder.cuspCoefficient P Y p j : ℂ) ∧
    WP.HigherOrder.ComplexCanonical.genusCoefficient P kernelReferenceRoot Y p j =
      (WP.HigherOrder.genusCoefficient P Y p j : ℂ)) ∧
  (∀ j d, 1 ≤ d.length → ∀ z ∈ Ω,
    ‖WP.HigherOrder.ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ ≤
      C * B^j * ((d.length + M*j : ℕ) : ℝ)^j * Real.exp (σ * d.sum)) ∧
  (∀ j p, 1 ≤ p → ∀ z ∈ Ω,
    ‖WP.HigherOrder.ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ +
      ‖WP.HigherOrder.ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ ≤
      C * B^j * ((p + M*j : ℕ) : ℝ)^j)

/-- Actual finite-genus remainders; this is a proposition, not an assumed producer. -/
def RecursiveGevreyOneRemainders (P : PsiTheory) (σ C B : ℝ) (M : ℕ) : Prop :=
  (∀ g d, 1 ≤ d.length → Stable g d.length →
    ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |profile P g d Y -
        ∑ j ∈ Finset.range L, profileCoefficient P Y d j / (complexity g d.length : ℝ)^j| ≤
        C * B^L * ((d.length + M*L : ℕ) : ℝ)^L /
          (complexity g d.length : ℝ)^L * Real.exp (σ*d.sum)) ∧
  (∀ g p, 1 ≤ p → Stable g p →
    ∀ L : ℕ, 1 ≤ L → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |cuspCorrection P g p Y -
        ∑ j ∈ Finset.range L, cuspCoefficient P Y p j / (complexity g p : ℝ)^j| +
      |genusCorrection P g p Y -
        ∑ j ∈ Finset.range L, genusCoefficient P Y p j / (complexity g p : ℝ)^j| ≤
        C * B^L * ((p + M*L : ℕ) : ℝ)^L / (complexity g p : ℝ)^L)

/-- Proposition D.9: one common C/B/M and one common complex domain for both clauses. -/
theorem recursive_gevrey_one (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log kernelReferenceRadius) :
    ∃ (Ω : Set ℂ) (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      RecursiveGevreyOneCoefficients P σ Ω C B M ∧
      RecursiveGevreyOneRemainders P σ C B M := by
  exact WP.HigherOrder.V5.actual_recursive_gevrey_one P σ hσ hσρ

/-- Formal coefficient clause D.36, kept separate from actual remainder production. -/
theorem recursive_gevrey_one_coefficients (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log kernelReferenceRadius) :
    ∃ (Ω : Set ℂ) (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      RecursiveGevreyOneCoefficients P σ Ω C B M := by
  obtain ⟨K, A₀, hΩ, hΩv, hcover, hρ, hK, hA₀, hR, hunit, hraw,
    hR0, hR', hA, hAb, hcoef, hbound, hcrit, hmom, hsmallA, hsmallB, hphysical⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      WP.HigherOrder.ComplexCanonical.common_complex_canonical_inputs))
  obtain ⟨T, hT, hsmall⟩ := hsmallB P
  have hhol := WP.HigherOrder.V5.canonical_holomorphy_from_actual_inputs
    kernelReferenceDomain hΩ P kernelReferenceRoot kernelReferenceRadius K A₀ T
    hρ hK hA₀ hT
    (fun l => (hcoef l).2.1) (fun l => (hcoef l).2.2.1)
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    hA hAb (fun v d => (hsmallA P v d).1) hsmall
  obtain ⟨C, B, m, hC, hB, hm, hprofile, hscalar⟩ :=
    WP.HigherOrder.V5.canonical_coefficients_gevrey_one_on kernelReferenceDomain P
      kernelReferenceRoot kernelReferenceRadius K A₀ T σ hρ hK hA₀ hT hσ hσρ
      (fun z hz l => (hbound z hz l).2.1)
      (fun z hz l => (hbound z hz l).2.2)
      (fun z hz => (hAb z hz).2) hsmall
  let M : ℕ := max 2 ⌈m⌉₊
  have hmM : m ≤ (M : ℝ) := (Nat.le_ceil m).trans
    (Nat.cast_le.mpr (le_max_right 2 ⌈m⌉₊))
  have hM : 2 ≤ M := le_max_left _ _
  refine ⟨kernelReferenceDomain, C, B, M, hC, hB, hM, ?_⟩
  refine ⟨hΩ, subset_rfl, hcover, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j d _hd
    exact (hhol j).1 d
  · intro j p _hp
    exact ⟨(hhol j).2.1 p, (hhol j).2.2 p⟩
  · intro j d _hd Y hY
    exact (hphysical P Y hY j).1 d
  · intro j p _hp Y hY
    exact ⟨(hphysical P Y hY j).2.1 p, (hphysical P Y hY j).2.2 p⟩
  · intro j d _hd z hz
    have hbase : (d.length : ℝ)+m*j ≤ ((d.length+M*j : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hmM (Nat.cast_nonneg j)]
    exact (hprofile j d z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase j)
        (mul_nonneg hC.le (pow_nonneg hB.le j))) (Real.exp_pos _).le)
  · intro j p hp z hz
    have hbase : (p : ℝ)+m*j ≤ ((p+M*j : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hmM (Nat.cast_nonneg j)]
    exact (hscalar j p hp z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbase j) (mul_nonneg hC.le (pow_nonneg hB.le j)))

/-- True remainder clause D.37 for all L, including invalid-degree parents. -/
theorem recursive_gevrey_one_remainders (P : PsiTheory) (σ : ℝ)
    (hσ : 0 < σ) (hσρ : σ < Real.log kernelReferenceRadius) :
    ∃ (C B : ℝ) (M : ℕ), 0 < C ∧ 0 < B ∧ 2 ≤ M ∧
      RecursiveGevreyOneRemainders P σ C B M := by
  exact WP.HigherOrder.V5.actual_recursive_gevrey_one_remainders P σ hσ hσρ

/-- FE11's common-domain single-factorial bound; the coefficient definitions remain unchanged. -/
theorem marked_coefficients_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      GevreyOneExtensionPair (logarithmicMarkedCoefficient P p) (markedCoefficient P p) C B := by
  exact WP.HigherOrder.V5.markedCoefficient_common_complex_gevrey_one P p hp

/-- The complete v5 Theorem8.2, with a linear order window and a single factorial. -/
theorem full_marked_expansion (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      GevreyOneExtensionPair (logarithmicMarkedCoefficient P p) (markedCoefficient P p) C B ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.pi*markedF P g p (XR Y)/markedModel g p Y -
          ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.log (Real.pi*markedF P g p (XR Y)/markedModel g p Y) -
          ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, H ≤ (complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
          |Real.pi*markedF P g p (XR Y)/markedModel g p Y -
            ∑ j ∈ Finset.range (⌊c'*(complexity g p : ℝ)⌋₊+1),
              markedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
                C'*Real.exp (-a*(complexity g p : ℝ))) := by
  exact WP.HigherOrder.V5.actual_full_marked_expansion P p hp

/-- The complete v5 Theorem10.2, retaining the exact Poisson-corrected scale at k=0. -/
theorem canonical_expansion (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      GevreyOneExtension (extractedCoefficient P p) C B ∧
      (∀ j, extractedCoefficient P p j 0 = markedCoefficient P p j 0) ∧
      (∀ g k K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) →
        let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
        |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
          ∑ j ∈ Finset.range (K+1), extractedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g k : ℕ, H ≤ (complexity g p : ℝ) →
          let Y := densityY (2*(k : ℝ)/(complexity g p : ℝ))
          |realCoeff (iteratedDeriv p (Phi P g)) k/extractionQ g p k -
            ∑ j ∈ Finset.range (⌊c'*(complexity g p : ℝ)⌋₊+1),
              extractedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
                C'*Real.exp (-a*(complexity g p : ℝ))) := by
  exact WP.HigherOrder.V5.actual_canonical_expansion P p hp

/-- The complete v5 absolute expansion in the original explicit geometric realization. -/
theorem absolute_expansion (P : PsiTheory) (G : External.WeilPeterssonGeometry P) :
    ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      (∀ g K : ℕ, g₀ ≤ g → (K : ℝ) ≤ c*(2*(g : ℝ)-1) → ∀ n : ℕ,
        |External.cuspVolume G g n/leadingVolume g n -
          ∑ j ∈ Finset.range (K+1), absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(2*(g : ℝ)-1)^(K+1)) ∧
      (∀ g : ℕ, g₀ ≤ g → ∀ j n : ℕ,
        |absoluteCoefficient P j g n| ≤ C*B^j*(j.factorial : ℝ)) ∧
      (∃ C' : ℝ, 0 < C' ∧ ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
        |External.cuspVolume G g n/leadingVolume g n-1| ≤ C'/(g : ℝ)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, g₀ ≤ g → ∀ n : ℕ,
          |External.cuspVolume G g n/leadingVolume g n -
            ∑ j ∈ Finset.range (⌊c'*(2*(g : ℝ)-1)⌋₊+1),
              absoluteCoefficient P j g n/(2*(g : ℝ)-1)^j| ≤
                C'*Real.exp (-a*(g : ℝ))) := by
  exact WP.HigherOrder.V5.actual_absolute_expansion P G

end WP.V5.Task2.HigherOrder
