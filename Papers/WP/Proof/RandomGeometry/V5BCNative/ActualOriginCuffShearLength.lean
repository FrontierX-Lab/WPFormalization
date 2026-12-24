import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeckShearWords
import Papers.WP.Proof.Geometry.HyperbolicClassification
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The trace and closed-geodesic length of an original physical shear word
are differentiable in the finitely many original shear coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC

/-- A finite actual route with one chosen shear index at each crossing. -/
def actualOriginIndexedPhysicalSideWord {k : ℕ} (W : List (Fin 3 × Fin k × Fin 3))
    (s : Fin k → ℝ) : SL(2, ℝ) :=
  (W.map fun w => actualOriginPhysicalSideWord (w.1,s w.2.1,w.2.2)).prod

private theorem analytic_at_product_SL2_entries {k : ℕ}
    {A B : (Fin k → ℝ) → SL(2, ℝ)} {s : Fin k → ℝ}
    (ha : ∀ i j : Fin 2, AnalyticAt ℝ (fun x => A x i j) s)
    (hb : ∀ i j : Fin 2, AnalyticAt ℝ (fun x => B x i j) s) (i j : Fin 2) :
    AnalyticAt ℝ (fun x => (A x * B x) i j) s := by
  convert ((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j)) using 1
  funext x
  simp only [Pi.add_apply,Pi.mul_apply,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two]

set_option maxHeartbeats 1200000 in
-- The two fixed frame turns elaborate as literal SL matrix factors.
/-- Both cyclic turns and actual shear crossings occur in the analytic
SL word, allowing repetitions of the same physical shear. -/
theorem actual_origin_indexed_physical_side_word_entries_analytic {k : ℕ}
    (W : List (Fin 3 × Fin k × Fin 3)) (i j : Fin 2) :
    AnalyticOnNhd ℝ (fun s : Fin k → ℝ => actualOriginIndexedPhysicalSideWord W s i j)
      Set.univ := by
  intro s _
  induction W generalizing i j with
  | nil => exact analyticAt_const
  | cons w W ih =>
    have hS (a b : Fin 2) : AnalyticAt ℝ
        (fun x : Fin k → ℝ => actualOriginShearTransition (x w.2.1) a b) s :=
      (actual_origin_shear_transition_entries_analytic a b _ (Set.mem_univ _)).comp
        ((ContinuousLinearMap.proj w.2.1 : (Fin k → ℝ) →L[ℝ] ℝ).analyticAt s)
    let L : SL(2, ℝ) := actualOriginIdealCyclicTurn ^ w.1.val
    let R : SL(2, ℝ) := actualOriginIdealCyclicTurn ^ w.2.2.val
    let T (x : Fin k → ℝ) := actualOriginShearTransition (x w.2.1)
    have hLT : ∀ a b : Fin 2, AnalyticAt ℝ (fun x => (L*T x) a b) s :=
      analytic_at_product_SL2_entries (fun _ _ => analyticAt_const) hS
    have hLTR : ∀ a b : Fin 2, AnalyticAt ℝ (fun x => (L*T x*R) a b) s :=
      analytic_at_product_SL2_entries hLT (fun _ _ => analyticAt_const)
    change AnalyticAt ℝ (fun x => ((L*T x*R) * actualOriginIndexedPhysicalSideWord W x) i j) s
    exact analytic_at_product_SL2_entries hLTR ih i j

/-- The literal matrix trace of an original indexed physical route. -/
def actualOriginPhysicalWordTrace {k : ℕ} (W : List (Fin 3 × Fin k × Fin 3))
    (s : Fin k → ℝ) : ℝ := Matrix.trace (actualOriginIndexedPhysicalSideWord W s).val

/-- The original physical route trace is analytic in the genuine shears. -/
theorem actual_origin_physical_word_trace_analytic {k : ℕ} (W : List (Fin 3 × Fin k × Fin 3)) :
    AnalyticOnNhd ℝ (actualOriginPhysicalWordTrace W) Set.univ := by
  intro s hs
  have h := (actual_origin_indexed_physical_side_word_entries_analytic W 0 0 s hs).add
    (actual_origin_indexed_physical_side_word_entries_analytic W 1 1 s hs)
  convert h using 1
  funext x
  exact Matrix.trace_fin_two (actualOriginIndexedPhysicalSideWord W x).val

/-- The physical closed-geodesic length read from a route's literal
absolute trace above the parabolic threshold. -/
def actualOriginPhysicalWordLength {k : ℕ} (W : List (Fin 3 × Fin k × Fin 3))
    (s : Fin k → ℝ) : ℝ := 2 * Real.arcosh (|actualOriginPhysicalWordTrace W s| / 2)

/-- Actual axial length is differentiable on its whole genuine open trace domain. -/
theorem actual_origin_physical_word_length_differentiableOn {k : ℕ}
    (W : List (Fin 3 × Fin k × Fin 3)) :
    DifferentiableOn ℝ (actualOriginPhysicalWordLength W)
      {s | 2 < |actualOriginPhysicalWordTrace W s|} := by
  intro s hs
  have ht : 2 < |actualOriginPhysicalWordTrace W s| := hs
  have ht₀ : actualOriginPhysicalWordTrace W s ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at ht
    norm_num at ht
  have ha := (actual_origin_physical_word_trace_analytic W s (Set.mem_univ _)).differentiableAt
  have hb : DifferentiableAt ℝ (fun x : Fin k → ℝ => |actualOriginPhysicalWordTrace W x|) s :=
    (differentiableAt_abs ht₀).comp s ha
  have hc : DifferentiableAt ℝ (fun x => |actualOriginPhysicalWordTrace W x| / 2) s := by
    simp only [div_eq_mul_inv]
    exact hb.mul (differentiableAt_const _)
  have hd : (|actualOriginPhysicalWordTrace W s| / 2) ∈ Set.Ioi 1 := by
    rw [Set.mem_Ioi]
    linarith only [ht]
  have he := (Real.differentiableAt_arcosh hd).comp s hc
  exact ((differentiableAt_const _).mul he).differentiableWithinAt

private theorem absolute_trace_SL2_conj (Q M : SL(2, ℝ)) :
    |Matrix.trace (Q*M*Q⁻¹).val| = |Matrix.trace M.val| := by
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_mul_comm,
    ←Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel_left]

/-- The genuine indexed route reads the physical length of the original PSL
holonomy. This is unchanged by the common frame and the lift sign. -/
theorem actual_origin_physical_word_length_eq_original_holonomy {k : ℕ}
    (W : List (Fin 3 × Fin k × Fin 3)) (s : Fin k → ℝ) (G Q : SL(2, ℝ))
    (hG : G = Q * actualOriginIndexedPhysicalSideWord W s * Q⁻¹ ∨
      G = -(Q * actualOriginIndexedPhysicalSideWord W s * Q⁻¹))
    (hAx : 2 < |Matrix.trace G.val|) :
    physicalLength (QuotientGroup.mk G : PSL2) = actualOriginPhysicalWordLength W s := by
  have hTr : |Matrix.trace G.val| = |actualOriginPhysicalWordTrace W s| := by
    rcases hG with h | h
    · rw [h]
      exact absolute_trace_SL2_conj _ _
    · rw [h,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,abs_neg]
      exact absolute_trace_SL2_conj _ _
  change translationLength G = _
  rw [translationLength_eq_arcosh G hAx,hTr]
  rfl

end WP.V5.Brownian.BC
