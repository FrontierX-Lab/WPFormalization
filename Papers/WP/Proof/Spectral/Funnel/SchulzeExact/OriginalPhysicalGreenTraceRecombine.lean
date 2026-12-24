import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalRelativeRegularTrace

/-! The finite squared physical localizations recombine the whole
measured relative Green diagonal and precisely one simple low pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory WP.V5.Stage1.GoodPantsLowerCount
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving.Next
open scoped BigOperators NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The original reduced compact and individual end trace readouts
recombine on the same fundamental domain. The partition counts the
localized actual pole masses with exactly their original coefficients. -/
theorem original_physical_reduced_relative_green_integral_sum
    {ι : Type*} [Fintype ι] (s : ℝ≥0) (r w : ℝ)
    (core : OrbitSurface (sourceGroup s) → ℝ)
    (ends : ι → OrbitSurface (sourceGroup s) → ℝ)
    (hSq : ∀ q, core q ^ 2 + ∑ j, ends j q ^ 2 = 1)
    (endDiagonal : ι → ℍ → ℂ) (C : ℂ) (E : ι → ℂ)
    (mC : ℝ) (mE : ι → ℝ) (hMass : mC + ∑ j, mE j = 1) :
    let Γ := sourceGroup s
    let D := OrbitSurface.fundamentalDomain Γ
    let P := originalInitialGreenDifferenceProfile r w
      (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    let J (x : ℍ) := orbitRegularizedGreenDifferenceKernel Γ P
      (OrbitSurface.projection Γ x) (OrbitSurface.projection Γ x)
    let K (x : ℍ) := ((core (OrbitSurface.projection Γ x)) ^ 2 : ℝ) * J x
    let L (j : ι) (x : ℍ) :=
      ((ends j (OrbitSurface.projection Γ x)) ^ 2 : ℝ) * J x - endDiagonal j x
    let pole (v : ℝ) := ((modelEnergy s.val : ℂ) - (v : ℂ) * (1 - (v : ℂ)))⁻¹
    IntegrableOn K D → (∀ j, IntegrableOn (L j) D) →
    ((∫ x in D,K x) = C + (mC : ℂ) * (pole r - pole w)) →
    (∀ j, (∫ x in D,L j x) = E j + (mE j : ℂ) * (pole r - pole w)) →
    (∫ x in D,J x - ∑ j, endDiagonal j x) = C + (∑ j, E j) + (pole r - pole w) := by
  intro Γ D P J K L pole hKi hLi hK hL
  classical
  have hS (x : ℍ) : J x - ∑ j, endDiagonal j x = K x + ∑ j, L j x := by
    simp only [K,L,Finset.sum_sub_distrib,← Finset.sum_mul]
    rw [← add_sub_assoc,← add_mul,← Complex.ofReal_sum,← Complex.ofReal_add,hSq,
      Complex.ofReal_one,one_mul]
  calc
    _ = (∫ x in D,K x + ∑ j, L j x) := integral_congr_ae (Filter.Eventually.of_forall hS)
    _ = (∫ x in D,K x) + ∑ j, ∫ x in D,L j x := by
      rw [integral_add hKi (integrable_finsetSum _ (fun j _ => hLi j)),
        integral_finsetSum _ (fun j _ => hLi j)]
    _ = _ := by
      simp only [hK,hL,Finset.sum_add_distrib,← Finset.sum_mul,← Complex.ofReal_sum]
      have hM : (mC : ℂ) + (↑(∑ j, mE j) : ℂ) = 1 := by
        rw [← Complex.ofReal_add,hMass,Complex.ofReal_one]
      calc
        _ = C + (∑ j, E j) +
            ((mC : ℂ) + (↑(∑ j, mE j) : ℂ)) * (pole r - pole w) := by ring
        _ = _ := by rw [hM,one_mul]

end WP.V5.Spectral.SchulzeExact
