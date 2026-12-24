import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSamples

/-! A fixed finite family of monomials in the curvature parameters suffices at every point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

open WP.External.TopPairing WP.External
variable (κ : Type) [Fintype κ]

theorem expansion_power (d k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (f : (κ → ℝ) → I → ℝ), Continuous f ∧
      ∀ (Ω : Alt d 2) (H : κ → Alt d 2), ∃ z : I → Alt d (2 * k), ∀ c : κ → ℝ,
        power (Ω + ∑ i, c i • H i) k = ∑ i, f c i • z i := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, continuous_const, fun Ω H =>
      ⟨fun _ => actualRealContinuousFormOne (RealModel d), fun c => ?_⟩⟩
    simp [power]
  | succ k ih =>
    obtain ⟨I, _, f, hf, h⟩ := ih
    let u (c : κ → ℝ) (i : Option κ) := i.elim 1 c
    have hu (i : Option κ) : Continuous (fun c : κ → ℝ => u c i) := by
      cases i with
      | none => exact continuous_const
      | some i => exact continuous_apply i
    refine ⟨I × Option κ, inferInstance, fun c i => f c i.1 * u c i.2,
      continuous_pi fun i => ((continuous_apply i.1).comp hf).mul (hu i.2), ?_⟩
    intro Ω H
    let T := actualRealContinuousWedge (E := RealModel d) (2 * k) 2
    let v (j : Option κ) := j.elim Ω H
    obtain ⟨z, hz⟩ := h Ω H
    refine ⟨fun i => T (z i.1) (v i.2), fun c => ?_⟩
    have he : Ω + ∑ i, c i • H i = ∑ j : Option κ, u c j • v j := by
      simp [Fintype.sum_option, u, v]
    rw [power, hz, he, Fintype.sum_prod_type, map_sum T, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_apply, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_smul]

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
