import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponent
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistAxisWindow
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootKleinBall

/-! Local reachability on the actual complement of a waist, when the
witnessing lift is required to stay in the prescribed physical root ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.DeckPathBorel WP.V5.Local.WindowGroup
open WP.Geometry.HyperbolicDirichlet

/-- An actual lift of the second point is reached across no waist inside
the physical root ball. The chord stays in the ball by Klein convexity. -/
def waistSideReachableInBall (Γ : SurfaceGroup) (a : PSL2) (R : ℝ) (x y : ℍ) : Prop :=
  dist UpperHalfPlane.I x ≤ R ∧
    ∃ g : PSL2, g ∈ Γ.val.group ∧ dist UpperHalfPlane.I (g • y) ≤ R ∧
      clearWaistChord Γ a x (g • y)

/-- This portion of the complement relation is determined by the original
finite deck configuration, with explicit bounds on the tested lifts and
the waist's actual period. -/
theorem waistSideReachableInBall_agrees_of_fullWindow
    {Γ Δ : SurfaceGroup} (n : ℕ) (hWindow : actualFullWindow Γ n = actualFullWindow Δ n)
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (haΔ : a ∈ Δ.val.group)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (z₀ x y : ℍ) (hz₀ : z₀ ∈ axisSet a)
    (hzR : dist UpperHalfPlane.I z₀ ≤ R₀) (hy : dist UpperHalfPlane.I y ≤ R)
    (hBudget : R₀ + R + P ≤ n) (hR : 2 * R ≤ n) :
    waistSideReachableInBall Γ a R x y ↔ waistSideReachableInBall Δ a R x y := by
  have hGroup (g : PSL2) (hg : dist UpperHalfPlane.I (g • y) ≤ R) :
      g ∈ Γ.val.group ↔ g ∈ Δ.val.group := by
    have hd : dist (g • y) (g • UpperHalfPlane.I) ≤ R := by
      rwa [(isometry_smul ℍ g).dist_eq, dist_comm]
    have hD : displacement g ≤ n := by
      change dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ n
      linarith only [dist_triangle UpperHalfPlane.I (g • y) (g • UpperHalfPlane.I),
        hd, hg, hR]
    have hEq : g ∈ (actualFullWindow Γ n).atoms ↔ g ∈ (actualFullWindow Δ n).atoms :=
      hWindow ▸ Iff.rfl
    simpa only [mem_actualFullWindow, hD, and_true] using hEq
  have hClear (q : ℍ) (hx : dist UpperHalfPlane.I x ≤ R) (hq : dist UpperHalfPlane.I q ≤ R) :
      clearWaistChord Γ a x q ↔ clearWaistChord Δ a x q := by
    unfold clearWaistChord
    exact forall_congr' fun t => not_congr (
      translatedAxis_agrees_of_fullWindow n hWindow a haΓ haΔ f hf P hP hTrans
        R₀ R z₀ (kleinSegment x q t) hz₀ hzR (kleinSegment_in_rootBall R x q hx hq t) hBudget)
  constructor
  · rintro ⟨hx, g, hg, hY, hC⟩
    exact ⟨hx, g, (hGroup g hY).mp hg, hY, (hClear _ hx hY).mp hC⟩
  · rintro ⟨hx, g, hg, hY, hC⟩
    exact ⟨hx, g, (hGroup g hY).mpr hg, hY, (hClear _ hx hY).mpr hC⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
