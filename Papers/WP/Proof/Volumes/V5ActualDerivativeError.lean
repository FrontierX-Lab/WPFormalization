import Papers.WP.Proof.HigherOrder.V5ActualMGFIdentities

/-! Uniform control of the genuine finite-genus Euler log derivative follows
from the proved transport residual and bounded actual transport coefficient. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientLaw
open WP WP.Analysis Set Filter
open scoped Topology

lemma actual_log_derivative_error_bound (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      ∀ x ∈ Ioo (0:ℝ) xCritical,
        |euler (fun z => Real.log (markedF P g p z)) x-
          (complexity g p:ℝ)*Psi x| ≤ C*Psi x := by
  obtain ⟨C,hC,G,hbound⟩ := transport_equation_proof P p hp
  obtain ⟨B,hB,hbeta⟩ := ratioSaddle_transportBeta_bound p
  refine ⟨C+B,by positivity,max 2 G,le_max_left _ _,?_⟩
  intro g hg x hx
  have hg2 : 2 ≤ g := (le_max_left _ _).trans hg
  have hgG : G ≤ g := (le_max_right _ _).trans hg
  have hs : Stable g p := by unfold Stable; omega
  have hh1 : (1:ℝ) ≤ complexity g p := by
    exact_mod_cast (show 1 ≤ complexity g p by unfold complexity; omega)
  have hh : 0 < (complexity g p:ℝ) := by linarith
  let Y : ℝ := inverseY x
  have hbranch := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hY : Y ∈ Ico (0:ℝ) y₀ := hbranch.1
  have hroot : XR Y = x := hbranch.2
  have hYpos : 0 < Y := by
    by_contra hn
    have hzero : Y = 0 := le_antisymm (le_of_not_gt hn) hY.1
    rw [hzero,XR_zero] at hroot
    linarith [hx.1]
  have hpsi : 0 < Psi x := by
    rw [←hroot]
    exact ratioSaddle_mean_pos Y ⟨hYpos,hY.2⟩
  let f : ℝ → ℝ := fun z => Real.log (markedF P g p z)
  have hchain : deriv (fun t => f (XR t)) Y = deriv f x*a Y := by
    have hd := (markedLogF_analyticAt P g p hp hs x hx).differentiableAt.hasDerivAt
    have hd' : HasDerivAt f (deriv f x) (XR Y) := by rw [hroot]; exact hd
    have he := (hd'.comp Y (XR_hasDerivAt Y)).deriv
    exact he
  have hscale : x = A Y*r Y*Psi x*a Y := by
    have hscl := ratioSaddle_x_over_a Y hY
    rw [hroot] at hscl
    exact (div_eq_iff (a_pos Y hY).ne').mp hscl
  have heuler : euler f x = Psi x*(A Y*r Y*deriv (fun t => f (XR t)) Y) := by
    rw [euler,hchain]
    calc
      _ = (A Y*r Y*Psi x*a Y)*deriv f x := by rw [←hscale]
      _ = _ := by ring
  have herr := hbound g hgG Y hY
  have hbet := hbeta Y ⟨hY.1,hY.2.le⟩
  have hraw : |A Y*r Y*deriv (fun t => f (XR t)) Y-(complexity g p:ℝ)| ≤ C+B := by
    calc
      _ = |(A Y*r Y*deriv (fun t => f (XR t)) Y-
          ((complexity g p:ℝ)+transportBeta p Y))+transportBeta p Y| := by congr 1; ring
      _ ≤ |A Y*r Y*deriv (fun t => f (XR t)) Y-
          ((complexity g p:ℝ)+transportBeta p Y)|+|transportBeta p Y| := abs_add_le _ _
      _ ≤ C/(complexity g p:ℝ)+B := add_le_add herr hbet
      _ ≤ C+B := by
        have hdiv : C/(complexity g p:ℝ) ≤ C := by
          apply (div_le_iff₀ hh).mpr
          nlinarith
        linarith
  change |euler f x-(complexity g p:ℝ)*Psi x| ≤ (C+B)*Psi x
  rw [heuler,show Psi x*(A Y*r Y*deriv (fun t => f (XR t)) Y)-
      (complexity g p:ℝ)*Psi x =
      Psi x*(A Y*r Y*deriv (fun t => f (XR t)) Y-(complexity g p:ℝ)) by ring,
    abs_mul,abs_of_pos hpsi]
  exact (mul_le_mul_of_nonneg_left hraw hpsi.le).trans_eq (mul_comm _ _)

end WP.V5.Stage1.CoefficientLaw
