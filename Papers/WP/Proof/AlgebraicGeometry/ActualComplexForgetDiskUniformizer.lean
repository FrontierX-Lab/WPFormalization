import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTangent

/-! An algebraic parameter has a simple zero in every analytic parameter disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open WP.AlgebraicGeometry.CurveGenus SignedDegree
variable {w : X} (T : Parameter p V w)

theorem uniformizer (h : D.point 0 = T.s) :
    D.readOn T.t 0 = 0 ∧ deriv (D.readOn T.t) 0 ≠ 0 := by
  let _ : IsAffine T.W := T.affine
  have hl : ⊤ ≤ D.point 0 ⁻¹ᵁ T.W := h.symm ▸ T.inside
  let e := actualMarkedOpenEvaluation (D.point 0) T.W hl
  have he : RingHom.ker e = Ideal.span {T.t} := by
    unfold e
    rw [show actualMarkedOpenEvaluation (D.point 0) T.W hl =
      actualMarkedOpenEvaluation T.s T.W T.inside from by congr 1]
    exact T.kernel
  have ht : D.readOn T.t 0 = 0 := by
    rw [D.readOn_eq _ hl]
    change T.t ∈ RingHom.ker e
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨ht,?_⟩
  intro hn
  have hz := mem_closedBall_self (x := (0 : ℂ)) D.pos.le
  obtain ⟨s,hs⟩ := D.read_tangent hz hl
  let u := affineGroundConstants p T.W (e s)
  have hw : s - u ∈ RingHom.ker e := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr
      (actualMarkedOpenEvaluation_ground p (D.point 0) (D.ground_eq hz) T.W hl (e s)).symm
  rw [he,Ideal.mem_span_singleton] at hw
  obtain ⟨a,ha⟩ := hw
  have hf : D.readOn s =ᶠ[𝓝 0] fun z => (D.readOn T.t * D.readOn a) z + e s := by
    filter_upwards [D.on_open hz hl,closedBall_mem_nhds (0 : ℂ) D.pos] with z hm hr
    rw [Pi.mul_apply,D.readOn_eq _ hm,D.readOn_eq _ hm,D.readOn_eq _ hm,← map_mul,← ha,map_sub]
    rw [show actualMarkedOpenEvaluation (D.point z) T.W hm u = e s from
      actualMarkedOpenEvaluation_ground p _ (D.ground_eq hr) _ hm _]
    exact (sub_add_cancel _ _).symm
  apply hs
  have hg := (((D.analytic_readOn T.t hz hl).differentiableAt.hasDerivAt.mul
    (D.analytic_readOn a hz hl).differentiableAt.hasDerivAt).add_const (e s)).deriv
  rw [hf.deriv_eq,hg,hn,ht,zero_mul,zero_mul,add_zero]

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
