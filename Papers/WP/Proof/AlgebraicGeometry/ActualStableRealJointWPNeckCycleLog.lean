import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkPhase
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionCoordinates
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Covering.Quotient

/-! The logarithm of a periodic nonzero reading and its constant integer increment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open WP.CircleLift WP.Topology.PlanarJordanBridge
open Surface.Sphere.Monodromy

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


theorem periodic_log {f : ℝ → ℂ} {d : ℝ} (hc : Continuous f)
    (hn : ∀ t, f t ≠ 0) (hp : Periodic f d) :
    ∃ (H : ℝ → ℂ) (n : ℤ), Continuous H ∧ (∀ t, Complex.exp (H t) = f t) ∧
      ∀ t, H (t+d) = H t + n * Ω := by
  let F : C(ℝ,ℂ) := ⟨f,hc⟩
  have h : ∀ a, F a ∈ ({0} : Set ℂ)ᶜ := hn
  obtain ⟨H,⟨_,e⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀ := 0) (Complex.exp_log (hn 0)) h
  have he (t : ℝ) : Complex.exp (H t) = f t := congrFun e _
  obtain ⟨n,hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((he (0+d)).trans ((hp 0).trans (he 0).symm))
  refine ⟨H,n,H.continuous,he,?_⟩
  let A : C(ℝ,ℂ) := ⟨fun t => H (t+d),H.continuous.comp (continuous_id.add continuous_const)⟩
  let B : C(ℝ,ℂ) := ⟨fun t => H t + n * Ω,H.continuous.add continuous_const⟩
  have hA : Complex.exp ∘ A = F := funext fun t => (he _).trans (hp t)
  have hB : Complex.exp ∘ B = F := funext fun t =>
    (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,rfl⟩).trans (he t)
  have eq : A = B := (Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀ := 0) (e₀ := A 0) (congrFun hA 0) h).unique ⟨rfl,hA⟩ ⟨hn'.symm,hB⟩
  exact fun t => DFunLike.congr_fun eq t

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
