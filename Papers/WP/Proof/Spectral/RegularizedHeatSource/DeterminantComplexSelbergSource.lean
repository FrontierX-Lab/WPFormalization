import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantSelbergLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergComplexEulerProduct

/-! The actual determinant Selberg germ is a complex continuation of the
literal Euler product on the same physical WP surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualEisensteinResidualSource
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

include hGraph E hE in
/-- The physical WP Selberg derivative in (19.17) is the derivative of
the original oriented complex Euler product continued through one. -/
theorem actual_wp_selberg_complex_continuation {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    AnalyticAt ℂ (actualWpSelbergLocalAnalytic W X) 1 ∧
      actualWpSelbergLocalAnalytic W X 1 = 0 ∧
      HasDerivAt (actualWpSelbergLocalAnalytic W X)
        (Complex.ofReal (Real.exp (Real.eulerMascheroniConstant-actualWpOrbitalHeatIntegral W X))) 1 ∧
      ∀ᶠ s : ℂ in 𝓝[{z : ℂ | 1<z.re}] 1,
        actualWpSelbergLocalAnalytic W X s =
          actualOrientedSelbergEuler (sourceLift W g n hs X).group s := by
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) (sourceLift W g n hs X)
  obtain ⟨hA,hZero,hDer,hReal⟩ := actual_wp_selberg_local_germ W hGraph E hE hs X
  exact ⟨hA,hZero,hDer,
    actual_oriented_selberg_euler_eventuallyEq_of_real _ hf _ hA hReal⟩

end WP.V5.Stage1.RegularizedHeat
