import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTotal

/-! Any full ring chart contributes only its logarithmic envelope off the compact regular part. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

open Extension

variable (K : Set (source hr).Orbits) {b B : ℝ}

def reaches (x : Surface hr R) :=
  ∃ (r : ℝ) (p : ℂ), RingChart μ R A r p ∧
    (∀ w ∈ ringSet r p, ‖w‖ = r ∨ ‖p / w‖ = r → site R (A.value w) ∈ K) ∧
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ r ∧ ‖p / w‖ ≤ ‖w‖ ∧ A.value w = x

theorem reach_bound (hc : on_compact μ U K b)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (h : reaches μ R A K (parametrization hr D.disk z)) :
    covers μ U R A (Real.exp (b + Real.log 8)) D z := by
  obtain ⟨r,p,hg,hb,w,hn,hw,hp,he⟩ := h
  have he' : D.disk.point z = (A.value w).point := by rw [he,param_point hr D.disk hz]
  refine ring_covers μ U R D A hg ?_ hz he' hn hw hp
  intro v hv he
  have hne : v ≠ 0 := by
    intro hz'
    subst v
    simp only [norm_zero,div_zero] at he
    exact hg.pos.ne' (he.elim id id).symm
  exact compact_ratio μ U R hc _ (hb v hv he) (tube_ring R A hg.ordinary hg.pos hv hne).2

theorem pointwise {ι : Type} [Fintype ι] (E : ι → Band hr R)
    (hc : on_compact μ U K b) (hB : 0 ≤ B)
    (hh : ∀ x : Surface hr R, (∀ i, x ≠ Surface.marked hr i) → site R x ∉ K →
      ∃ j, reaches μ R (E j) K x)
    {z : ℂ} (hz : z ∈ tsupport (Wₖ)) (hn : z ≠ 0)
    (hl : -B ≤ fibreRatio μ (S.patch k) U z) :
    entropy μ U R S k z ≤ max b B * mass U R S k z +
      Cylinder.cost B (Real.exp (b + Real.log 8)) * ∑ j, strip R S k (E j) z := by
  obtain ⟨ht,ho⟩ := cell_point R S k hz hn
  have hm := Cylinder.cost_nonneg hB (Real.exp_pos (b + Real.log 8)).le
  let x := parametrization hr (Dₖ) z
  have hx : ∀ i, x ≠ Surface.marked hr i := fun i he =>
    ho i ((param_point hr (Dₖ) ht).symm.trans (congrArg Surface.point he))
  by_cases h : site R x ∈ K
  · have hu := compact_ratio μ U R hc _ h hx
    rw [show x = parametrization hr (S.patch k).disk z from rfl,
      ratio_at μ U R (S.patch k) ht ho] at hu
    exact (regular_contribution μ U R S k hl hu).trans (le_add_of_nonneg_right
      (mul_nonneg hm (Finset.sum_nonneg fun _ _ => strip_nonneg R S k _ z)))
  obtain ⟨j,hj⟩ := hh x hx h
  have he := reach_bound μ U R (S.patch k) _ K hc ht hj
  refine (entropy_le μ U R S k (E j) hB (S.weight_inner k hz) hl he).trans ?_
  exact le_add_of_nonneg_of_le (mul_nonneg (hB.trans (le_max_right _ _))
    (mass_nonneg U R S k z)) (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => strip_nonneg R S k (E j) z) (Finset.mem_univ j)) hm)

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
