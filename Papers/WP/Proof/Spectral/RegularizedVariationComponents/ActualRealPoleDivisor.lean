import Papers.WP.Proof.Spectral.EisensteinPhase.ActualRealPoleList
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualCount
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Mathlib.Analysis.Meromorphic.Divisor

/-! The genuine determinant divisor on the original residual interval.
Finiteness comes from the compact meromorphic divisor, independently of
the scattering phase decomposition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology
namespace WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ResidualPoleProposal CriticalScattering
open WP.V5.Stage1.ResidueRank WP.V5.Task2.CriticalMoving.PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

/-- Construct the exact real residual divisor of the same physical
scattering determinant. Zeroes and possible scalar cancellation at one
are handled by the actual meromorphic order. -/
theorem actual_scattering_real_divisor
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      (∀ x : ℝ, 1 / 2 < x → x ≤ 1 →
        MeromorphicAt (scatteringDeterminant Γ C E) (x : ℂ) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) < 0 ↔
          0 < poleMultiplicity s (x : ℂ)) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) < 0 →
          meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) =
            ((-(poleMultiplicity s (x : ℂ) : ℤ)) : WithTop ℤ))) :=
  EisensteinPhase.actual_scattering_real_divisor_native Γ C E hE hf

/-- The actual real determinant poles satisfy the original topological
count independently of the phase sign or its Dirichlet-series constant. -/
theorem actual_scattering_real_divisor_count
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      (∀ x : ℝ, 1 / 2 < x → x ≤ 1 →
        MeromorphicAt (scatteringDeterminant Γ C E) (x : ℂ) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) < 0 ↔
          0 < poleMultiplicity s (x : ℂ)) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) < 0 →
          meromorphicOrderAt (scatteringDeterminant Γ C E) (x : ℂ) =
            ((-(poleMultiplicity s (x : ℂ) : ℤ)) : WithTop ℤ))) ∧
      M ≤ 2 * CompleteFiniteType.geometricGenus Γ hf + CompleteFiniteType.cuspNumber Γ - 2 := by
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  obtain ⟨M,s,hs,hD⟩ := actual_scattering_real_divisor Γ C E hE hf
  have hCount := actual_residue_producer_real_pole_count Γ C E hG hE hf M s hs
    (by
      intro x hx hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      have ho := hD (s i) (hs i).1 (hs i).2
      exact ho.2.2 (ho.2.1.mpr hp))
    (Classical.actual_eisenstein_residue_gram Γ C E hG)
  have hM : M ≤ CompleteFiniteType.negativeEuler Γ hf := by
    exact_mod_cast hCount.trans (Classical.actual_full_small_point_count Γ hG hf)
  have hEuler := CompleteFiniteType.negativeEuler_eq Γ hf
  exact ⟨M,s,hs,hD,by omega⟩

/-- The original full half-plane divisor and topological count follow
from the constructed real divisor and ordinary regularity at the
remaining complex points. The sign of the scattering phase is not used. -/
theorem actual_scattering_halfplane_divisor_count_of_regular_complement
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hRegular : ∀ z : ℂ, 1 / 2 < z.re → (z.im ≠ 0 ∨ 1 < z.re) →
      MeromorphicAt (scatteringDeterminant Γ C E) z ∧
        0 ≤ meromorphicOrderAt (scatteringDeterminant Γ C E) z) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      actualPoleDictionary (scatteringDeterminant Γ C E) s ∧
      M ≤ 2 * CompleteFiniteType.geometricGenus Γ hf + CompleteFiniteType.cuspNumber Γ - 2 := by
  obtain ⟨M,s,hs,hD,hCount⟩ := actual_scattering_real_divisor_count Γ C E hE hf
  refine ⟨M,s,hs,?_,hCount⟩
  intro z hz
  by_cases hReal : z.im = 0 ∧ z.re ≤ 1
  · have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hReal.1.symm)
    rw [←he]
    exact hD z.re hz hReal.2
  · have hOutside : z.im ≠ 0 ∨ 1 < z.re := by
      by_cases hImag : z.im = 0
      · exact Or.inr (lt_of_not_ge (fun h => hReal ⟨hImag,h⟩))
      · exact Or.inl hImag
    have ho := hRegular z hz hOutside
    have hAbsent : poleMultiplicity s z = 0 := by
      apply Finset.card_eq_zero.mpr
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro he
      refine hReal ⟨?_, ?_⟩
      · simpa only [Complex.ofReal_im] using (congrArg Complex.im he).symm
      · rw [← he, Complex.ofReal_re]
        exact (hs j).2
    refine ⟨ho.1,?_,?_⟩
    · simp only [hAbsent,lt_irrefl,iff_false]
      exact not_lt_of_ge ho.2
    · exact fun h => (not_lt_of_ge ho.2 h).elim

end WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
