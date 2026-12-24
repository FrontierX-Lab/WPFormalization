import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeight

/-! One derivative in the passive product, including zero-order factors. -/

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

variable [DecidableEq ι]

def manyFactor (s : ℝ) (i : I₁) (y : V) (j : ι) : ℝ :=
  (∏ b ∈ Finset.univ.erase j,
    iteratedDeriv (k b) (rise s) (K.otherMoment (τ b) (u b) i y)) *
    iteratedDeriv (k j + 1) (rise s) (K.otherMoment (τ j) (u j) i y)

theorem many_deriv (i : I₁) {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.manyWeight u L τ hK hL k hs hu).value i) y =
      ∑ j, K.manyFactor u τ k s i y j • fderiv ℝ (K.otherMoment (τ j) (u j) i) y := by
  let W := fun j =>
    let h := (cross_rise_profile hs hu (k j)).choose_spec.choose_spec
    K.jointProfile (L j) hK (hL j) (τ j) (order_rise_smooth s (k j)) h.2.2 h.2.1
  have hW (j : ι) : fderiv ℝ ((W j).value i) y =
      iteratedDeriv (k j + 1) (rise s) (K.otherMoment (τ j) (u j) i y) •
        fderiv ℝ (K.otherMoment (τ j) (u j) i) y := by
    let h := (cross_rise_profile hs hu (k j)).choose_spec.choose_spec
    rw [iteratedDeriv_succ]
    exact K.joint_profile_deriv (L j) hK (hL j) (τ j)
      (order_rise_smooth s (k j)) h.2.2 h.2.1 i hy
  change fderiv ℝ (fun z => ∏ j, (W j).value i z) y = _
  rw [fderiv_finsetProd (g := fun j => (W j).value i)
    (fun j _ => ((W j).smooth i _ hy).differentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hW,smul_smul]
  rfl

theorem many_factor_bound (hs : 0 < s) (i : I₁) (y : V) (j : ι) :
    ‖K.manyFactor u τ k s i y j‖ * s ^ ((∑ b, k b) + 1) ≤
      (∏ b ∈ Finset.univ.erase j, (high_profile (k b)).choose) *
        (high_profile (k j + 1)).choose := by
  have he : ((∑ b, k b) + 1) =
      (∑ b ∈ Finset.univ.erase j, k b) + (k j + 1) := by
    rw [← add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [manyFactor,norm_mul,he,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (many_product_bound k (Finset.univ.erase j)
    (fun b => K.otherMoment (τ b) (u b) i y) hs)
    ((high_profile (k j + 1)).choose_spec.2 s _ hs)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hs.le _))
    (Finset.prod_nonneg fun b _ => (high_profile (k b)).choose_spec.1)

theorem many_factor_off (hs : 0 < s) (i : I₁) (y : V) (j : ι)
    (hm : K.otherMoment (τ j) (u j) i y ∉ Set.Ioo (s / 2) (3 * s)) :
    K.manyFactor u τ k s i y j = 0 := by
  rw [manyFactor,order_rise_off hs hm,mul_zero]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
