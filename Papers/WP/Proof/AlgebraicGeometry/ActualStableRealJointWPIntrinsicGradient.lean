import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPoincare

/-! A local infinitesimal projective motion obtained from the developing map alone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

variable {d : ℕ} {x : Model d} {p : ℂ} {q : ℂ → ℂ} {J : Model d →L[ℝ] Model d}
    {φ : Model d × ℂ → ℝ} {g : Model d × ℂ → ℂ}

local notation "Z₀" => (ver (Model d) 1, ver (Model d) Complex.I)

variable {ψ : Model d × ℂ → ℝ}

theorem path_germ (J : Model d →L[ℝ] Model d) (g : Model d × ℂ → ℂ) (v : Model d)
    (he : φ =ᶠ[𝓝 (x, q p)] ψ) (hq : ContinuousAt q p) :
    developedPath J φ g x q v =ᶠ[𝓝 p] developedPath J ψ g x q v := by
  have ht : Tendsto (fun z => (x, q z)) (𝓝 p) (𝓝 (x, q p)) :=
    (continuousAt_const.prodMk hq).tendsto
  have hl := lift_germ (show asComplex φ =ᶠ[𝓝 (x, q p)] asComplex ψ from
    he.fun_comp Complex.ofReal) Z₀ (basePair J v)
  filter_upwards [ht.eventually hl, ht.eventually (dz_germ Z₀ hl)] with z hz hy
  funext s
  simp only [developedPath, framePath, frameMap, movingFrame, flowPosition, drift, phaseDrift,
    hz, hy]

theorem velocity_germ (J : Model d →L[ℝ] Model d) (g : Model d × ℂ → ℂ) (v : Model d)
    (he : φ =ᶠ[𝓝 (x, q p)] ψ) (hq : ContinuousAt q p) :
    velocityField (developedPath J φ g x q v) =ᶠ[𝓝 p]
      velocityField (developedPath J ψ g x q v) := by
  filter_upwards [path_germ J g v he hq] with z hz
  unfold velocityField
  rw [hz]

def intrinsicPath (J : Model d →L[ℝ] Model d) (g : Model d × ℂ → ℂ) :=
  developedPath J (poincareLog g) g

theorem intrinsic_derivative (J : Model d →L[ℝ] Model d) (hq : ∀ᶠ z in 𝓝 p, SmoothAt q z)
    (h : ∀ᶠ y in 𝓝 (x, q p), RegularMap g y) :
    ∃ m : PSL2, ∀ v, let U := intrinsicPath J g x q v
      Jet (U p) (velocityField U p) ∧ ContDiffAt ℝ ∞ (velocityField U) p ∧
      ∀ w, fderiv ℝ (velocityField U) p w =
        act m (deformation J (poincareLog g) v (x, q p) (fderiv ℝ q p w)) := by
  obtain ⟨f, hs, hd, he⟩ := map_extension h
  obtain ⟨m, hm⟩ := developed_derivative J hs hq hd
  refine ⟨m, fun v => ?_⟩
  have ht := hq.self_of_nhds.continuousAt
  have hv := velocity_germ J g v he ht
  obtain ⟨hj, hh, hk⟩ := hm v
  dsimp only [intrinsicPath]
  refine ⟨?_, hh.congr_of_eventuallyEq hv.symm, fun w => ?_⟩
  · rw [← hv.self_of_nhds, ← (path_germ J g v he ht).self_of_nhds]
    exact hj
  rw [← hv.fderiv_eq, hk, deformation, deformation,
    (beltrami_germ he Z₀ (basePair J v)).self_of_nhds]

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
