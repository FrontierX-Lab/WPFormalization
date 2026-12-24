import Papers.WP.Proof.RandomGeometry.V5BCNative.UntrimmedCuspPacking
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! Distinct unit cusps give the same packings in the original native quotient. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian

/-- The original root and the distances on the original native PSL quotient
are used. The given lift supplies the same primitive parabolic cusp classes. -/
theorem original_native_untrimmed_cusp_packing
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [Infinite (ParabolicCuspClass l.group)]
    (o : OrbitSurface Γ) (K : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ L : ℝ, 0 < L → 4 * a ≤ L →
      ∃ x : Fin K → OrbitSurface Γ,
        (∀ i, quotientDistance Γ (x i) o ≤ 3 * L / 4) ∧
        (∀ i j, i ≠ j → L ≤ quotientDistance Γ (x i) (x j)) := by
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let e := liftEquiv Γ l
  obtain ⟨a, ha, hP⟩ := original_untrimmed_cusp_packing l.group (e.symm o) K
  refine ⟨a, ha, ?_⟩
  intro L hL hLarge
  obtain ⟨x, hnear, hsep⟩ := hP L hL hLarge
  refine ⟨fun i => e (x i), ?_, ?_⟩
  · intro i
    have h := lift_distance Γ l (x i) (e.symm o)
    change dist (x i) (e.symm o) = quotientDistance Γ (e (x i)) (e (e.symm o)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h ▸ hnear i
  · intro i j hij
    have h := lift_distance Γ l (x i) (x j)
    exact h ▸ hsep i j hij

end WP.V5.Brownian
