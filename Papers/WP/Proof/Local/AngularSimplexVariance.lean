import Papers.WP.Proof.Local.AngularSimplexCyclic

/-! Express the stationary regularized angular square by a symmetric integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

def angularEnergy (ε : ℝ) :=
  ∫ x in 0..Real.pi, H (Real.pi-x) * (actualRegularizedPoissonNumerator ε x *
    actualRegularizedCotangent ε x)

theorem angularEnergy_eq_mass (ε : ℝ) :
    angularEnergy ε =
      simplexMass (actualRegularizedAngularReward ε) (actualRegularizedAngularReward ε) H := by
  let F (x : ℝ) := H (Real.pi-x) *
    (actualRegularizedPoissonNumerator ε x * actualRegularizedCotangent ε x)
  have he := intervalIntegral.integral_comp_sub_left F Real.pi (a := 0) (b := Real.pi)
  rw [sub_self,sub_zero] at he
  change (∫ x in 0..Real.pi, F x) = _
  rw [← he,simplexMass]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [F]
  rw [sub_sub_cancel,actualRegularizedPoissonNumerator,actualRegularizedCotangent_reflect]
  have hi :
      (∫ y in 0..Real.pi-x, H (Real.pi-x-y) * actualRegularizedAngularReward ε y) =
      ∫ y in 0..Real.pi-x, actualRegularizedAngularReward ε y * H (Real.pi-x-y) :=
    intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)
  rw [hi]
  unfold actualRegularizedAngularReward
  ring

theorem angularEnergy_eq_cyclic {ε : ℝ} (hε : 0 < ε) :
    angularEnergy ε = triangleMass (weightedCyclic ε) / 3 := by
  rw [weightedCyclic_mass hε,angularEnergy_eq_mass]
  ring

theorem triangleMass_base :
    triangleMass angularTripleWeight = Real.pi^2 * J1 firstJ₀Zero / firstJ₀Zero :=
  (triangleMass_product H H H).trans simplexMass_base

end WP.V5.Brownian.StationaryAnalytic
