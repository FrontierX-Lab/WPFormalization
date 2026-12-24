import Papers.WP.Proof.Spectral.CriticalScattering.Ratio
import Mathlib.Analysis.Meromorphic.Order

/-! TYPE-ONLY proposal for Root review. No theorem inhabits this target and
no new axiom/admission is introduced. It records the classical pole
decomposition of the SAME computed determinant, not the paper's variation
bound, a phase identity, or a uniform estimate. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane BigOperators
namespace WP.V5.Stage1.RegularizedHeat.ResidualPoleProposal
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

def poleMultiplicity {M : ℕ} (s : Fin M → ℝ) (z : ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => (s j : ℂ) = z)).card

/-- The list counts precisely the actual determinant poles with their
orders, including s=1. Non-pole zeros are not incorrectly excluded. -/
def actualPoleDictionary (φ : ℂ → ℂ) {M : ℕ} (s : Fin M → ℝ) : Prop :=
  ∀ z : ℂ, 1 / 2 < z.re →
    MeromorphicAt φ z ∧
    (meromorphicOrderAt φ z < 0 ↔ 0 < poleMultiplicity s z) ∧
    (meromorphicOrderAt φ z < 0 →
      meromorphicOrderAt φ z = ((-(poleMultiplicity s z : ℤ)) : WithTop ℤ))

/-- Hide--Thomas, arXiv:2410.06093v2, Lemma 3.3 and Section 5 following
Iwaniec (11.9). The original width-one physical scalings and actual
Eisenstein continuation determine phi. Neither a pole-count bound nor the
OWN determinant-order/rank argument is included in this candidate. -/
def ClassicalActualResidualPoleTarget
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) : Prop :=
  EisensteinIdentification Γ C E → OrbitSurface.area Γ univ ≠ ⊤ →
    ∃ (M : ℕ) (s : Fin M → ℝ) (b : ℝ) (Splus : ℝ → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      actualPoleDictionary (scatteringDeterminant Γ C E) s ∧
      1 ≤ b ∧ Continuous Splus ∧ (∀ r, 0 ≤ Splus r) ∧
      ∀ r : ℝ,
        -(deriv (scatteringDeterminant Γ C E) ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) /
          scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)).re =
        2 * Real.log b + Splus r -
          ∑ j : Fin M, 2 * (s j - 1 / 2) / ((s j - 1 / 2) ^ 2 + r ^ 2)

end WP.V5.Stage1.RegularizedHeat.ResidualPoleProposal
