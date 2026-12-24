import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMassExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! An operator on length functions with unstable children set to zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

abbrev Family := ℕ → List ℝ → ℝ

def observed : Family := fun g L => (volumeAt (g,L)).toReal
def paired : Family := fun g L => boundaryValue g L.length L.get

def stable (V : Family) (g : ℕ) (L : List ℝ) : ℝ :=
  if WP.Stable g L.length then V g L else 0

def edgeTerm (V : Family) (g : ℕ) (x : ℝ) (L : List ℝ) (j : Fin L.length) :=
  ∫ t, t * fourMarkedNormalizedGap x (L.get j) t *
    stable V g (t :: L.eraseIdx j.val) ∂ray

def handleTerm (V : Family) (g : ℕ) (x : ℝ) (L : List ℝ) :=
  if g = 0 then (0 : ℝ) else
    ∫ t, ∫ s, t * s * fourMarkedNormalizedGap x 0 (t + s) *
      stable V (g-1) (t :: s :: L) ∂ray ∂ray

def splitTerm (V : Family) (g k : ℕ) (p : ℕ → Bool) (x : ℝ) (L : List ℝ) :=
  ∫ t, ∫ s, t * s * fourMarkedNormalizedGap x 0 (t + s) *
    stable V k (t :: choose p L) *
    stable V (g-k) (s :: choose (fun i => !p i) L) ∂ray ∂ray

def step (V : Family) (g : ℕ) (x : ℝ) (L : List ℝ) :=
  (∑ j, edgeTerm V g x L j) + (1 / 2 * handleTerm V g x L +
    1 / 2 * ∑ k ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range L.length).powerset,
      splitTerm V g k (fun i => decide (i ∈ I)) x L)

def Law (V : Family) : Prop :=
  ∀ g x (L : List ℝ), 2 ≤ WP.complexity g (L.length + 1) → 0 < x → (∀ t ∈ L, 0 < t) →
    V g (x :: L) = step V g x L

theorem observed_stable : stable observed = observed := by
  funext g L
  unfold stable
  split
  · rfl
  next h =>
    unfold WP.Stable at h
    simp [observed, volumeAt, h]

theorem observed_step (g : ℕ) (x : ℝ) (L : List ℝ) :
    step observed g x L = cutVolume g x L := by
  unfold step handleTerm splitTerm edgeTerm
  rw [observed_stable]
  rfl

theorem observed_law : Law observed := by
  intro g x L hc hx hp
  rw [observed_step]
  exact actualWP_positive_recursion g x L hx hp hc

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
