import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRay

/-! Keep the chosen axis at the cusp and retain at most g minus two other active cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem cap_replace (hs : 2 < 2 * g + n) (i : Fin n) (L : Fin n → ℝ) (t : ℝ) :
    CapTest hs i (Function.update L i t) ↔ CapTest hs i L := by
  have hm (R : ℝ) : intervalMass g i (Function.update L i t) R = intervalMass g i L R := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg (fun S => x * (actualWPModuliMeasure g n S univ).toReal)
      (by ext j; by_cases h : j = i <;> simp [h])
  simp only [CapTest,hm,Drop.cap_update]

def active (L : Fin n → ℝ) := Finset.univ.filter fun i => 0 < L i

theorem active_scale {t : ℝ} (ht : 0 < t) (L : Fin n → ℝ) :
    active (fun j => t * L j) = active L := by
  ext j
  simp [active,mul_pos_iff_of_pos_left ht]

theorem active_update (L : Fin n → ℝ) (i : Fin n) :
    active (Function.update L i 0) = (active L).erase i := by
  ext j
  by_cases h : j = i
  · simp [active,h]
  simp [active,h]

def FixedCaps : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ), (∀ j, 0 ≤ L j) →
    L i = 0 → 2 * n + (active L).card < 3 * g - 3 → CapTest (g := g) (by omega) i L

def SmallCaps : Prop :=
  ∀ (g n : ℕ) (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ), (∀ j, 0 ≤ L j) →
    L i = 0 → 2 * n + (active L).card < 3 * g - 3 →
    ∀ᶠ t in 𝓝[>] (0 : ℝ), CapTest (g := g) (by omega) i (fun j => t * L j)

theorem fixed_small (h : FixedCaps) : SmallCaps := by
  intro g n hg i L hL hi hn
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h g n hg i _ (fun j => mul_nonneg (le_of_lt ht) (hL j)) (by simp [hi])
    (by rw [active_scale ht]; exact hn)

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
