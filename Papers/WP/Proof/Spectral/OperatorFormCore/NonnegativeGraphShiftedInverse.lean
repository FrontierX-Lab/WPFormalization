import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Antilipschitz

noncomputable section
set_option autoImplicit false

open Set
open scoped CStarAlgebra InnerProductSpace Topology

namespace WP.V5.Spectral.OperatorFormCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem complex_inner_self_re (x : E) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private def graphShiftByOne (A : E →ₗ.[ℂ] E) : A.graph →L[ℂ] E :=
  ((ContinuousLinearMap.snd ℂ E E) + (ContinuousLinearMap.fst ℂ E E)).comp A.graph.subtypeL

private theorem graphShiftByOne_first_le (A : E →ₗ.[ℂ] E)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : E) (A u)).re) (p : A.graph) :
    ‖p.val.1‖ ≤ ‖graphShiftByOne A p‖ := by
  obtain ⟨u, hu, hAu⟩ := A.mem_graph_iff.mp p.property
  have hInner : 0 ≤ (inner ℂ p.val.1 p.val.2).re := by
    rw [← hu, ← hAu]
    exact hPos u
  have hShift : graphShiftByOne A p = p.val.2 + p.val.1 := rfl
  have hBound : ‖p.val.1‖ ^ 2 ≤ ‖p.val.1‖ * ‖graphShiftByOne A p‖ := by
    calc
      _ ≤ (inner ℂ p.val.1 (graphShiftByOne A p)).re := by
        rw [hShift, inner_add_right, Complex.add_re, complex_inner_self_re]
        exact le_add_of_nonneg_left hInner
      _ ≤ ‖inner ℂ p.val.1 (graphShiftByOne A p)‖ := Complex.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  refine le_of_not_gt fun hlt => ?_
  have hFirstPos : 0 < ‖p.val.1‖ := (norm_nonneg _).trans_lt hlt
  exact (not_lt_of_ge hBound) (by
    simpa only [pow_two] using mul_lt_mul_of_pos_left hlt hFirstPos)

/-- For the fixed closed self-adjoint graph, nonnegativity alone makes its shifted
inverse a positive contraction. -/
theorem nonnegative_selfAdjoint_graph_shiftedInverse (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : E) (A u)).re) :
    ∃ R : E →L[ℂ] E,
      (∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ + R y = y) ∧
      (∀ u : A.domain, R (A u + (u : E)) = (u : E)) ∧
      IsSelfAdjoint R ∧ spectrum ℝ R ⊆ Icc 0 1 := by
  let B := graphShiftByOne A
  letI : IsClosed (A.graph : Set (E × E)) := hClosed
  letI : CompleteSpace A.graph := IsClosed.completeSpace_coe
  have hBound (p : A.graph) : ‖p‖ ≤ 2 * ‖B p‖ := by
    have hFirst : ‖p.val.1‖ ≤ ‖B p‖ := graphShiftByOne_first_le A hPos p
    have hSecond : ‖p.val.2‖ ≤ 2 * ‖B p‖ := by
      calc
        _ = ‖B p - p.val.1‖ := by
          change ‖p.val.2‖ = ‖(p.val.2 + p.val.1) - p.val.1‖
          rw [add_sub_cancel_right]
        _ ≤ ‖B p‖ + ‖p.val.1‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [two_mul]
          exact add_le_add le_rfl hFirst
    change max ‖p.val.1‖ ‖p.val.2‖ ≤ _
    exact max_le (hFirst.trans (by linarith [norm_nonneg (B p)])) hSecond
  have hAnti : AntilipschitzWith 2 B := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    simpa only [dist_eq_norm, map_sub, NNReal.coe_ofNat] using hBound (p - q)
  have hRangeClosed : IsClosed (B.range : Set E) := hAnti.isClosed_range B.uniformContinuous
  have hOrth : B.rangeᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    have hAdj : (y, -y) ∈ A.adjoint.graph := by
      rw [A.adjoint_graph_eq_graph_adjoint hA.dense_domain, Submodule.mem_adjoint_iff]
      intro a b hab
      let p : A.graph := ⟨(a, b), hab⟩
      have hz := (B.range.mem_orthogonal y).mp hy (B p) ⟨p, rfl⟩
      change inner ℂ (b + a) y = 0 at hz
      change inner ℂ b y - inner ℂ a (-y) = 0
      rwa [inner_neg_right, sub_neg_eq_add, ← inner_add_left]
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at hAdj
    have h := graphShiftByOne_first_le A hPos ⟨(y, -y), hAdj⟩
    change ‖y‖ ≤ ‖-y + y‖ at h
    simpa only [neg_add_cancel, norm_zero, norm_le_zero_iff] using h
  have hSurj : B.range = ⊤ := by
    have hTop : B.range.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
    exact hRangeClosed.submodule_topologicalClosure_eq.symm.trans hTop
  let C := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hAnti.injective) hSurj
  let R := ((ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL).comp C.symm.toContinuousLinearMap
  have hR (y : E) : R y = (C.symm y).val.1 := rfl
  have hRight (y : E) : ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ + R y = y := by
    let p := C.symm y
    obtain ⟨u, hu, hAu⟩ := A.mem_graph_iff.mp p.property
    have hSum : p.val.2 + p.val.1 = y := C.apply_symm_apply y
    have huR : (u : E) = R y := hu
    refine ⟨huR ▸ u.property, ?_⟩
    have hU : (⟨R y, huR ▸ u.property⟩ : A.domain) = u := Subtype.ext huR.symm
    rw [hU, hAu, hR]
    exact hSum
  have hLeft (u : A.domain) : R (A u + (u : E)) = (u : E) := by
    let p : A.graph := ⟨((u : E), A u), A.mem_graph u⟩
    change R (C p) = _
    rw [hR, C.symm_apply_apply]
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hSymm : R.IsSymmetric := by
    intro x y
    obtain ⟨hx, hrx⟩ := hRight x
    obtain ⟨hy, hry⟩ := hRight y
    let u : A.domain := ⟨R x, hx⟩
    let v : A.domain := ⟨R y, hy⟩
    calc
      inner ℂ (R x) y = inner ℂ (R x) (A v + R y) :=
        congrArg (inner ℂ (R x)) hry.symm
      _ = inner ℂ (A u + R x) (R y) := by
        rw [inner_add_right, inner_add_left, hFormal u v]
      _ = inner ℂ x (R y) := congrArg (fun z => inner ℂ z (R y)) hrx
  have hSelf := hSymm.isSelfAdjoint
  have hRPos : 0 ≤ R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨hSelf, fun y => by
      obtain ⟨hy, hry⟩ := hRight y
      change 0 ≤ (inner ℂ (R y) y).re
      calc
        0 ≤ (inner ℂ (R y) (A ⟨R y, hy⟩ + R y)).re := by
          rw [inner_add_right, Complex.add_re, complex_inner_self_re]
          exact add_nonneg (hPos ⟨R y, hy⟩) (sq_nonneg _)
        _ = _ := congrArg (fun z => (inner ℂ (R y) z).re) hry⟩)
  have hNorm : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound R zero_le_one
    intro y
    have h := graphShiftByOne_first_le A hPos (C.symm y)
    change ‖R y‖ ≤ ‖C (C.symm y)‖ at h
    rwa [C.apply_symm_apply, ← one_mul ‖y‖] at h
  have hOne : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine ⟨R, hRight, hLeft, hSelf, fun x hx => ⟨spectrum_nonneg_of_nonneg hRPos hx, ?_⟩⟩
  calc
    x ≤ ‖x‖ := le_abs_self x
    _ ≤ ‖R‖ * ‖(1 : E →L[ℂ] E)‖ := spectrum.norm_le_norm_mul_of_mem hx
    _ ≤ 1 := by simpa only [one_mul] using mul_le_mul hNorm hOne (norm_nonneg _) zero_le_one

end WP.V5.Spectral.OperatorFormCore
