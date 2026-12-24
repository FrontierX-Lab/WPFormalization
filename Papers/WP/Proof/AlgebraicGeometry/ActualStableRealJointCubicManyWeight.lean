import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstScale

/-! Products of the measured profiles on all passive pairs, with a common scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary
open WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Surface Forget.Fibre Forget.Fibre.System Relative
attribute [local instance] finiteType
open Sparse

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "I₁" => Index (families hr₁)
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁

variable {ι : Type*} [Fintype ι] (u : ι → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (τ : ι → Equiv.Perm (Fin (n + 1)))
    (hK : ActualReflection (stable_succ hr) K.J)
    (hL : ∀ j, ActualReflection (stable_succ hr) (L j).J)
    (k : ι → ℕ) {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ a / 4)

omit [Fintype ι] in
theorem many_product_bound (J : Finset ι) (x : ι → ℝ) (hs : 0 < s) :
    ‖∏ j ∈ J, iteratedDeriv (k j) (rise s) (x j)‖ * s ^ (∑ j ∈ J, k j) ≤
      ∏ j ∈ J, (high_profile (k j)).choose := by
  rw [norm_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _))
    fun j _ => (high_profile (k j)).choose_spec.2 s (x j) hs

def manyWeight : CrossWeight hr :=
  let W := fun j =>
    let h := (cross_rise_profile hs hu (k j)).choose_spec.choose_spec
    K.jointProfile (L j) hK (hL j) (τ j) (order_rise_smooth s (k j)) h.2.2 h.2.1
  { value := fun i y => ∏ j, (W j).value i y
    smooth := fun i y hy => contDiffAt_prod (f := fun j => (W j).value i)
      fun j _ => (W j).smooth i y hy
    invariant := fun e y hy hi =>
      Finset.prod_congr rfl fun j _ => (W j).invariant e y hy hi
    bounded := by
      refine ⟨(∏ j, (high_profile (k j)).choose) / s ^ (∑ j, k j),?_⟩
      intro i y _
      exact (le_div_iff₀ (pow_pos hs _)).mpr (many_product_bound k Finset.univ
        (fun j => K.otherMoment (τ j) (u j) i y) hs) }

theorem many_value (i : I₁) (y : V) :
    (K.manyWeight u L τ hK hL k hs hu).value i y =
      ∏ j, iteratedDeriv (k j) (rise s) (K.otherMoment (τ j) (u j) i y) := rfl

theorem many_bound (i : I₁) (y : V) :
    ‖(K.manyWeight u L τ hK hL k hs hu).value i y‖ * s ^ (∑ j, k j) ≤
      ∏ j, (high_profile (k j)).choose :=
  many_product_bound k Finset.univ (fun j => K.otherMoment (τ j) (u j) i y) hs

theorem many_le (i : I₁) (y : V) :
    ‖(K.manyWeight u L τ hK hL k hs hu).value i y‖ ≤
      (∏ j, (high_profile (k j)).choose) * (s ^ (∑ j, k j))⁻¹ := by
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hs _)).mpr (K.many_bound u L τ hK hL k hs hu i y)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
