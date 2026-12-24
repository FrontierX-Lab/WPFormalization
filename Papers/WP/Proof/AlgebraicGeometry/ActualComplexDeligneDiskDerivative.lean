import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePointParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameCoefficient

/-! A principal kernel determines a simple zero on any immersed
coordinate disk, without an integrality assumption on the whole curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation



open Metric
variable {Y : Scheme.{0}} {p : Y ⟶ ground} {V W : Y.Opens} (T : Forget.Fibre.Disk p)

theorem restrict_read (h : V ≤ W) (hv : ⊤ ≤ T.point 0 ⁻¹ᵁ V) (s : Γ(Y,W)) :
    T.readOn (openCoefficientRestriction h s) =ᶠ[𝓝 0] T.readOn s := by
  filter_upwards [T.on_open (mem_closedBall_self T.pos.le) hv] with z hz
  rw [T.readOn_eq _ hz,T.readOn_eq _ (hz.trans ((T.point z).preimage_mono h))]
  exact Coefficients.evaluation_restrict (T.point z) hz h s

theorem simple [IsAffine V] (hv : ⊤ ≤ T.point 0 ⁻¹ᵁ V) (a : Γ(Y,V))
    (hk : RingHom.ker (actualMarkedOpenEvaluation (T.point 0) V hv) = Ideal.span {a}) :
    T.readOn a 0 = 0 ∧ deriv (T.readOn a) 0 ≠ 0 := by
  let ε := actualMarkedOpenEvaluation (T.point 0) V hv
  have ha : T.readOn a 0 = 0 := by
    rw [T.readOn_eq _ hv]
    change a ∈ RingHom.ker ε
    rw [hk]
    exact Ideal.subset_span (Set.mem_singleton _)
  refine ⟨ha,?_⟩
  have hz := mem_closedBall_self (x := (0 : ℂ)) T.pos.le
  obtain ⟨s,hs⟩ := T.read_tangent hz hv
  let c := affineGroundConstants p V (ε s)
  have h : s - c ∈ RingHom.ker ε := by
    rw [RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr
      (actualMarkedOpenEvaluation_ground p (T.point 0) (T.ground_eq hz) V hv (ε s)).symm
  rw [hk,Ideal.mem_span_singleton] at h
  obtain ⟨b,hb⟩ := h
  have he : T.readOn s =ᶠ[𝓝 0] fun z => T.readOn a z * T.readOn b z + ε s := by
    filter_upwards [T.on_open hz hv,closedBall_mem_nhds (0 : ℂ) T.pos] with z hv' hz'
    rw [T.readOn_eq _ hv',T.readOn_eq _ hv',T.readOn_eq _ hv',← map_mul,← hb,map_sub]
    have ec : actualMarkedOpenEvaluation (T.point z) V hv' c = ε s :=
      actualMarkedOpenEvaluation_ground p _ (T.ground_eq hz') _ hv' _
    rw [ec,sub_add_cancel]
  intro hn
  apply hs
  have h' := (((T.analytic_readOn a hz hv).differentiableAt.hasDerivAt.mul
    (T.analytic_readOn b hz hv).differentiableAt.hasDerivAt).add_const (ε s)).deriv
  rw [he.deriv_eq]
  exact h'.trans (by rw [hn,ha,zero_mul,zero_mul,add_zero])

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
