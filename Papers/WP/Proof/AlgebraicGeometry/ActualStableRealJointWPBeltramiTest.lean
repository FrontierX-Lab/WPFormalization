import Papers.WP.Proof.Analysis.PlanarRegularity.DbarConvolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-! Compactly supported test functions and L² directional derivatives on the plane. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

abbrev Plane := Lp ℂ 2 (volume : Measure ℂ)

def tests : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, by simp [HasCompactSupport]⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1, hf.2.comp_left (g := fun z => c • z)
    (smul_zero c)⟩

abbrev Test := ↥tests

theorem smooth (u : Test) : ContDiff ℝ ∞ u.val := u.property.1
theorem compact (u : Test) : HasCompactSupport u.val := u.property.2

def D (v : ℂ) (u : Test) : ℂ → ℂ := fun z => fderiv ℝ u.val z v

theorem smooth_D (v : ℂ) (u : Test) : ContDiff ℝ ∞ (D v u) :=
  ((smooth u).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact_D (v : ℂ) (u : Test) : HasCompactSupport (D v u) :=
  ((compact u).fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℂ => A v) rfl

theorem D_mem (v : ℂ) (u : Test) : MemLp (D v u) 2 volume :=
  (smooth_D v u).continuous.memLp_of_hasCompactSupport (compact_D v u)

def partialL (v : ℂ) : Test →ₗ[ℂ] Plane where
  toFun u := (D_mem v u).toLp _
  map_add' u w := by
    apply Lp.ext
    filter_upwards [(D_mem v (u+w)).coeFn_toLp, (D_mem v u).coeFn_toLp, (D_mem v w).coeFn_toLp,
      Lp.coeFn_add ((D_mem v u).toLp _) ((D_mem v w).toLp _)] with z h hu hw he
    rw [h, he, Pi.add_apply, hu, hw]
    change fderiv ℝ (u.val + w.val) z v = _
    rw [fderiv_add ((smooth u).differentiable (by simp) z)
      ((smooth w).differentiable (by simp) z)]
    rfl
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(D_mem v (c • u)).coeFn_toLp, (D_mem v u).coeFn_toLp,
      Lp.coeFn_smul c ((D_mem v u).toLp _)] with z h hu he
    rw [h, RingHom.id_apply, he, Pi.smul_apply, hu]
    change fderiv ℝ (fun y => c * u.val y) z v = _
    rw [fderiv_const_mul ((smooth u).differentiable (by simp) z)]
    rfl

theorem partial_ae (v : ℂ) (u : Test) : partialL v u =ᵐ[volume] D v u :=
  (D_mem v u).coeFn_toLp

def hol : Test →ₗ[ℂ] Plane := partialL 1 - I • partialL I
def anti : Test →ₗ[ℂ] Plane := partialL 1 + I • partialL I

theorem hol_ae (u : Test) : hol u =ᵐ[volume] dz u.val := by
  filter_upwards [partial_ae 1 u, partial_ae I u,
    Lp.coeFn_smul I (partialL I u), Lp.coeFn_sub (partialL 1 u) (I • partialL I u)]
    with z h k l e
  rw [show hol u = partialL 1 u - I • partialL I u from rfl, e, Pi.sub_apply, l,
    Pi.smul_apply, h, k]
  rfl

theorem anti_ae (u : Test) : anti u =ᵐ[volume] dbar u.val := by
  filter_upwards [partial_ae 1 u, partial_ae I u,
    Lp.coeFn_smul I (partialL I u), Lp.coeFn_add (partialL 1 u) (I • partialL I u)]
    with z h k l e
  rw [show anti u = partialL 1 u + I • partialL I u from rfl, e, Pi.add_apply, l,
    Pi.smul_apply, h, k]
  rfl

end WP.Analysis.PlanarRegularity.Beltrami
