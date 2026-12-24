import Papers.WP.Proof.Spectral.NormalWeakH1.WeakH1

/-! TYPE ONLY, uninhabited classical density candidate. It contains no
Rayleigh-space approximation, minmax, eigenvalue/count or paper estimate. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Exactly normal smooth density in the SAME actual mass and tensor-gradient
L2 norms. Raw weak representatives may differ on null sets; convergence is
in actual Lp quotients, not pointwise or uniform convergence. -/
def CompactWeakH1DensityTarget : Prop :=
  ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
    (G : SmoothRealization X) (f : X→ℝ) (dx dy : ℕ→Plane→ℝ)
    (h : HasWeakH1Gradient X G.toConformalRealization f dx dy),
    ∃ phi : ℕ→C(X,ℝ),
      (∀ n, IsSmoothRealFunction X G.toConformalRealization (phi n)) ∧
      ∃ hphi : ∀ n, MemLp (phi n) 2 X.measure,
      ∃ hx : ∀ n, MemLp
        (weakComponent X G.toConformalRealization (strongChartX X G.toConformalRealization (phi n)))
          2 X.measure,
      ∃ hy : ∀ n, MemLp
        (weakComponent X G.toConformalRealization (strongChartY X G.toConformalRealization (phi n)))
          2 X.measure,
        Tendsto (fun n => (hphi n).toLp (phi n)) atTop (𝓝 (h.1.toLp f)) ∧
        Tendsto (fun n => (hx n).toLp
          (weakComponent X G.toConformalRealization (strongChartX X G.toConformalRealization (phi n))))
          atTop (𝓝 (h.2.1.toLp (weakComponent X G.toConformalRealization dx))) ∧
        Tendsto (fun n => (hy n).toLp
          (weakComponent X G.toConformalRealization (strongChartY X G.toConformalRealization (phi n))))
          atTop (𝓝 (h.2.2.1.toLp (weakComponent X G.toConformalRealization dy)))

end WP.V5.Spectral.NormalWeakH1
