import Papers.WP.Proof.Local.AngularSimplexTriple

/-! Symmetrize the regularized angular reward on the simplex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

def triangleMass (f : ℝ → ℝ → ℝ) :=
  ∫ x in 0..Real.pi, ∫ y in 0..Real.pi-x, f x y

theorem triangleMass_add {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (hg : Continuous (fun z : ℝ × ℝ => g z.1 z.2)) :
    triangleMass (fun x y => f x y + g x y) = triangleMass f + triangleMass g := by
  have hc (u : ℝ → ℝ → ℝ) (hu : Continuous (fun z : ℝ × ℝ => u z.1 z.2)) :
      Continuous (fun x => ∫ y in 0..Real.pi-x, u x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hu
      (continuous_const.sub continuous_id)
  unfold triangleMass
  rw [← intervalIntegral.integral_add ((hc f hf).intervalIntegrable _ _)
    ((hc g hg).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  exact intervalIntegral.integral_add
    ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)

theorem triangleMass_product (f g h : ℝ → ℝ) :
    triangleMass (fun x y => f x * g y * h (Real.pi-x-y)) = simplexMass f g h := by
  unfold triangleMass simplexMass
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]

def angularTripleWeight (a b : ℝ) := H a * H b * H (Real.pi-a-b)

def cyclicCotangent (ε a b c : ℝ) :=
  actualRegularizedCotangent ε a * actualRegularizedCotangent ε b +
  actualRegularizedCotangent ε b * actualRegularizedCotangent ε c +
  actualRegularizedCotangent ε c * actualRegularizedCotangent ε a

def weightedCyclic (ε a b : ℝ) := angularTripleWeight a b *
  cyclicCotangent ε a b (Real.pi-a-b)

theorem weightedCyclic_mass {ε : ℝ} (hε : 0 < ε) :
    triangleMass (weightedCyclic ε) =
      3 * simplexMass (actualRegularizedAngularReward ε) (actualRegularizedAngularReward ε) H := by
  let R := actualRegularizedAngularReward ε
  let f (x y : ℝ) := R x * R y * H (Real.pi-x-y)
  let g (x y : ℝ) := H x * R y * R (Real.pi-x-y)
  let h (x y : ℝ) := R x * H y * R (Real.pi-x-y)
  have hR : Continuous R := actualRegularizedAngularReward_continuous hε
  have hH := actual_H_continuous
  have hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := by unfold f; fun_prop
  have hg : Continuous (fun z : ℝ × ℝ => g z.1 z.2) := by unfold g; fun_prop
  have hh : Continuous (fun z : ℝ × ℝ => h z.1 z.2) := by unfold h; fun_prop
  have he : weightedCyclic ε = fun x y => (f x y + g x y) + h x y := by
    funext x y
    unfold weightedCyclic cyclicCotangent angularTripleWeight f g h R actualRegularizedAngularReward
    ring
  have hfg : Continuous (fun z : ℝ × ℝ => f z.1 z.2 + g z.1 z.2) := hf.add hg
  rw [he,triangleMass_add (f := fun x y => f x y + g x y) hfg hh,triangleMass_add hf hg]
  dsimp only [f,g,h]
  rw [triangleMass_product,triangleMass_product,triangleMass_product,
    simplexMass_outer hH hR hR,simplexMass_inner R H R]
  unfold R
  ring

end WP.V5.Brownian.StationaryAnalytic
