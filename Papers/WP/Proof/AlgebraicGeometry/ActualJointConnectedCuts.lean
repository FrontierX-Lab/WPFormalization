import Papers.WP.Proof.Tight.ConnectedOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual

/-! Connected tight cuts on the joint theory, for diverging and bounded cusp counts. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.TightConnected

open Set Filter
open scoped _root_.Topology

theorem joint_tight_connected_original_saddle :
    ∀ (k:ℕ) (B:ℝ) (_hB:0≤B)
    (gs ns:ℕ→ℕ) (_hg:Tendsto gs atTop atTop) (_hn:Tendsto ns atTop atTop)
    (ts:ℕ→Fin (2*k)→ℝ) (_ht:∀j i,ts j i∈Icc (0:ℝ) B),
    Tendsto (fun j=>connectedSaddleCoefficientRatio jointTheory k (gs j) (ns j) (ts j))
      atTop (𝓝 1) :=
  tight_connected_original_saddle jointTheory

theorem joint_tight_connected_original_scale :
    ∀ (gs ns:ℕ→ℕ)
    (_hg:Tendsto gs atTop atTop) (_hn:Tendsto ns atTop atTop),
    Tendsto (fun j=>tightParameterScale (inverseY (connectedSaddle (gs j) (ns j)))/
      tightScale ((ns j:ℝ)/(gs j:ℝ))) atTop (𝓝 1) :=
  tight_connected_original_scale

theorem joint_tight_connected_original_bounded :
    ∀ (k n:ℕ)
    (c:ℝ) (_hc:0<c) (B:ℝ) (_hB:0≤B) (gs:ℕ→ℕ) (_hg:Tendsto gs atTop atTop)
    (ts:ℕ→Fin (2*k)→ℝ) (_ht:∀j i,ts j i∈Icc (0:ℝ) B),
    Tendsto (fun j=>realCoeff (TightMoments.momentTightG jointTheory (gs j-k) (2*k)
      (fun i=>ts j i/tightParameterScale (inverseY (c/(complexity (gs j) 0:ℝ))))) n /
        (realCoeff (Phi jointTheory (gs j)) n*((4*r (inverseY (c/(complexity (gs j) 0:ℝ))))^k*
          ∏i,boundaryFactor 0 (ts j i)))) atTop (𝓝 1) :=
  tight_connected_original_bounded jointTheory

theorem joint_tight_connected_original_bounded_scale :
    ∀ (gs:ℕ→ℕ) (_hg:Tendsto gs atTop atTop)
    (n:ℕ) (c:ℝ) (_hc:0<c),
    Tendsto (fun j=>tightParameterScale (inverseY (c/(complexity (gs j) 0:ℝ)))/
      tightScale ((n:ℝ)/(gs j:ℝ))) atTop (𝓝 1) :=
  tight_connected_original_bounded_scale

end WP.TightConnected
