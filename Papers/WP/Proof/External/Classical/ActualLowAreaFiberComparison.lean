import Papers.WP.Proof.External.Classical.ActualFourMarkedClassesByCuspArea
import Papers.WP.Proof.External.Classical.ActualOneHoledClassesByCuspArea
import Papers.WP.Proof.External.Classical.ActualPositiveForgetfulCriterion

/-! Use a single choice of the three low-dimensional fibers for the numerical
realization and for the shifted-class integral. The orbit integrals of a
geometric measure remain separate inputs. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry WP.Geometry.MarkedFubiniStudy WP.Analysis.DifferentialPolynomials
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation
open WP.Geometry.ProjectiveStokes WP.Geometry.ProjectiveDeRham WP.Geometry.ProjectiveWedge
open WP.V5.GenuineChildCut WP.V5.GenuineChildCut.OneBoundary MeasureTheory
open scoped ENNReal

attribute [local instance] complexStableOnePointCohomologyCommRing

variable (D : ∀ g n, DMClasses.{0} g n)

/-- Identification of the supplied low fibers with the point and the two
coarse de Rham rings, using the chart integrals at zero boundary lengths. -/
def LowAreaFibers : Prop :=
  D 0 3 = actualTrinionPointClasses ∧
  (∃ (b : realProjectiveDGA.cycles) (h : b.val.val.1 = 0)
    (hc : (∫ z : ℂ, (formDensity b.val.val.2.2 false z).re) =
      (∑ _i : Fin 3, fourMarkedChannelMass 0 0).toReal),
    D 0 4 = fourMarkedClassesOfCuspArea b h hc) ∧
  ∃ (A : Type) (_ : CommRing A) (pull : RealProjectiveCohomology →+* A)
    (S : A) (push : A →+ RealProjectiveCohomology)
    (hS : S ^ 2 = -(pull markedShortCotangentClass * S))
    (hp : ∀ a, push (pull a * S) = a)
    (a : realProjectiveDGA.cycles) (h : a.val.val.1 = 0)
    (hc : (∫ z : ℂ, (formDensity a.val.val.2.2 false z).re) / 2 =
      (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
        ENNReal.ofReal (originalOneHoledHalfGap 0 (x 0)) *
          ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal),
    D 1 1 = oneHoledClassesOfCuspArea pull S push hS hp a h hc

/-- Use these very same fibers in the partition test. Neither the initial
numbers nor any low-dimensional relabelling is a separate assumption. -/
theorem partitionCriterion_of_area_fibers (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ σ : Equiv.Perm (Fin n),
      ∃ f : (D g n).Carrier →+* (D g n).Carrier,
        (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
        ∀ i, f ((D g n).psi i) = (D g n).psi (σ i))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → ForgetfulAt (D g n) (D g (n + 1))) :
    GeometricPartitionDVV D ↔
      ∃ J : IntersectionRealization.{0} topologicalPsiTheory, J.classes = D := by
  obtain ⟨ht, ⟨b, hb, hc, h4⟩, A, _, pull, S, push, hS, hp, a, ha, hk, h1⟩ := h
  have he : ∀ i, (D 0 4).kappa₁ = (D 0 4).psi i := by
    rw [h4]
    exact actualFourMarkedIntrinsicLogarithmicClass_eq_psi
  have hd : (D 0 4).integral (D 0 4).kappa₁ = 1 := by
    rw [h4]
    exact actualFourMarkedIntrinsicLogarithmicClass_pairing
  have hs : (D 0 4).kappa₁ ^ 2 = 0 := by
    rw [h4]
    exact fourMarked_logarithmic_square
  have hψ : (D 1 1).integral ((D 1 1).psi 0) = 1 / 24 := by
    rw [h1]
    exact complexStableOnePointCotangentPairing
  exact geometricPartitionDVV_iff_tauRealization D ht hψ
    (cotangentRelabelling_of_higher D hr ht he)
    (forgetfulPushforwardData_of_positive D ht he hd hs hf)

/-- The same fibers give the shifted mass in every stable type of dimension
at most one from just the three orbit formulas, allowing zero lengths. -/
theorem low_shifted_mass_of_unfolding (h : LowAreaFibers D)
    (M : ∀ _g n : ℕ, (Fin n → ℝ) → ℝ≥0∞)
    (ht : ∀ L : Fin 3 → ℝ, (∀ i, 0 ≤ L i) → M 0 3 L = 1)
    (h4 : ∀ L : Fin 4 → ℝ, (∀ i, 0 ≤ L i) →
      M 0 4 L = ∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ))
    (h1 : ∀ L : Fin 1 → ℝ, (∀ i, 0 ≤ L i) → M 1 1 L =
      ∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
        ENNReal.ofReal (originalOneHoledHalfGap (L 0) (x 0)) *
          ∏ j : Fin 1, ENNReal.ofReal (x j))
    (g n : ℕ) (L : Fin n → ℝ) (hs : Stable g n) (hL : ∀ i, 0 ≤ L i)
    (hd : dimension g n ≤ 1) :
    let C := D g n
    (M g n L).toReal = C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^
      dimension g n) / (dimension g n).factorial := by
  obtain ⟨et, ⟨b, hb, hc, e4⟩, A, _, pull, S, push, hS, hp, a, ha, hk, e1⟩ := h
  have hcases : (g = 0 ∧ n = 3) ∨ (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 1) := by
    unfold Stable at hs
    unfold dimension at hd
    omega
  dsimp only
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht L hL, ENNReal.toReal_one, et]
    exact (actualTrinion_shifted_class L).symm
  · rw [h4 L hL, fourMarkedChannelMass_sum L (hL 0), ENNReal.toReal_ofReal (by positivity),
      e4, show dimension 0 4 = 1 from rfl, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      (fourMarkedClassesOfCuspArea b hb hc).wolpert]
    exact (actualFourMarkedIntrinsicLogarithmicClass_shifted L).symm
  · rw [h1 L hL, e1]
    exact oneHoled_length_integral_of_cusp_area pull S push hS hp a ha hk L (hL 0)

end WP.External.TopPairing
