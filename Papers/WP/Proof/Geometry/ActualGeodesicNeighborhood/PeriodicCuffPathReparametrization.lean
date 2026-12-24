import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

/-! A genuine physical cuff reparametrized by variable arc phases is freely
homotopic to the same original periodic unit-speed cuff. -/

noncomputable section
set_option autoImplicit false

open Function
open scoped unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.External.ShortLoopStraighteningGeometry

/-- Two different phase choices making one genuine forward period yield
a free homotopy by ordinary interpolation in the real parameter. -/
theorem actual_periodic_cuff_freelyHomotopic_of_phase_paths
    {X : Type*} [TopologicalSpace X] (a : C(ℝ, X)) (L : ℝ) (hPer : Periodic a L)
    (f g : ClosedLoop X) (u v : C(I, ℝ))
    (hu : u 1 = u 0 + L) (hv : v 1 = v 0 + L)
    (hf : ∀ t, f.map t = a (u t)) (hg : ∀ t, g.map t = a (v t)) :
    f.FreelyHomotopic g := by
  let ρ (p : I × I) : ℝ := (1 - p.1.val) * u p.2 + p.1.val * v p.2
  refine ⟨{
    toHomotopy := {
      toFun := fun p => a (ρ p)
      continuous_toFun := a.continuous.comp (by dsimp [ρ]; fun_prop)
      map_zero_left := ?_
      map_one_left := ?_ }
    prop' := ?_ }⟩
  · intro t
    change a (ρ (0,t)) = f.map t
    simpa [ρ] using (hf t).symm
  · intro t
    change a (ρ (1,t)) = g.map t
    simpa [ρ] using (hg t).symm
  · intro t
    change a (ρ (t,0)) = a (ρ (t,1))
    have hPhase : ρ (t,1) = ρ (t,0) + L := by
      dsimp [ρ]
      rw [hu,hv]
      ring
    rw [hPhase,hPer]

end WP.V5.Stage1.GeodesicNeighborhood
