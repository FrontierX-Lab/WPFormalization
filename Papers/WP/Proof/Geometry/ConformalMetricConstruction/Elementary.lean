import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Geodesics

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ENNReal ContDiff
namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

theorem isC1Curve_const (p : M) : IsC1Curve A (fun _ : ℝ => p) := by
  refine ⟨continuous_const, fun i => ?_⟩
  exact contDiffOn_const

theorem curveSpeed_const (p : M) (t : ℝ) :
    curveSpeed w (fun _ : ℝ => p) t = 0 := by
  simp [curveSpeed, coordinateSpeed, Function.comp_def]

theorem curveLength_const (p : M) : curveLength w (fun _ : ℝ => p) = 0 := by
  simp [curveLength, curveSpeed_const]

theorem intrinsicEDist_le_curveLength {γ : ℝ → M} {p q : M}
    (hγ : IsC1Curve A γ) (hp : γ 0 = p) (hq : γ 1 = q) :
    intrinsicEDist w p q ≤ curveLength w γ := by
  exact iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le_of_le hp (iInf_le _ hq)))

theorem intrinsicEDist_self (p : M) : intrinsicEDist w p p = 0 := by
  apply le_antisymm _ bot_le
  exact (intrinsicEDist_le_curveLength w (isC1Curve_const p) rfl rfl).trans_eq
    (curveLength_const w p)

end WP.V5.Geometry.ConformalNormal.MetricConstruction
