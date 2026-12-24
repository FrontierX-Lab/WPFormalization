import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyEntries

/-! Regular moving eigenframes using the upper chart of ContinuousMarkedAxialPoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)

variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private def expandingRoot (A : SL₂) : ℝ := Real.exp (traceLength A / 2)

private theorem expandingRoot_pos (A : SL₂) : 0 < expandingRoot A := Real.exp_pos _

private theorem expandingRoot_gt_one (A : SL₂) (hA : 2 < Matrix.trace A.val) :
    1 < expandingRoot A :=
  Real.one_lt_exp_iff.mpr (half_pos (traceLength_pos A (by rwa [abs_of_pos (by linarith)])))

private theorem expandingRoot_trace (A : SL₂) (hA : 2 < Matrix.trace A.val) :
    Matrix.trace A.val = expandingRoot A + (expandingRoot A)⁻¹ := by
  have h := cosh_traceLength A (by rwa [abs_of_nonneg (by linarith)])
  rw [Real.cosh_eq,Real.exp_neg,abs_of_nonneg (by linarith)] at h
  dsimp only [expandingRoot]
  linarith

private def upperFrameDenominator (A : SL₂) : ℝ :=
  A 0 1 * ((expandingRoot A)⁻¹ - expandingRoot A)

private def upperFrameEntries (A : SL₂) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := expandingRoot A
  let d := upperFrameDenominator A
  !![A 0 1/d,A 0 1;(r-A 0 0)/d,r⁻¹-A 0 0]

private def upperFrame (A : SL₂) : SL₂ :=
  if hd : upperFrameDenominator A ≠ 0 then
    ⟨upperFrameEntries A,by
      rw [Matrix.det_fin_two]
      change A 0 1 / upperFrameDenominator A * ((expandingRoot A)⁻¹ - A 0 0) -
        A 0 1 * ((expandingRoot A - A 0 0) / upperFrameDenominator A) = 1
      field_simp [hd]
      unfold upperFrameDenominator
      ring⟩
  else 1

private theorem upperFrameDenominator_ne (A : SL₂)
    (hA : 2 < Matrix.trace A.val) (hB : A 0 1 ≠ 0) : upperFrameDenominator A ≠ 0 := by
  have hp := expandingRoot_gt_one A hA
  have hi := inv_lt_one_of_one_lt₀ hp
  exact mul_ne_zero hB (sub_ne_zero.mpr (by linarith))

private theorem upperFrame_conjugates (A : SL₂)
    (hA : 2 < Matrix.trace A.val) (hB : A 0 1 ≠ 0) :
    A = upperFrame A * axialDiagonal (traceLength A) * (upperFrame A)⁻¹ := by
  let r := expandingRoot A
  let μ := r⁻¹
  have hr : r ≠ 0 := (expandingRoot_pos A).ne'
  have hprod : r * μ = 1 := mul_inv_cancel₀ hr
  have hu := upperFrameDenominator_ne A hA hB
  have hF : (upperFrame A).val = upperFrameEntries A := by
    unfold upperFrame
    rw [dite_eq_left hu]
  have hT : A 0 0 + A 1 1 = r + μ := by
    simpa only [Matrix.trace_fin_two] using expandingRoot_trace A hA
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have hLam : r^2 - (A 0 0 + A 1 1) * r + 1 = 0 := by rw [hT]; nlinarith only [hprod]
  have hμ : μ^2 - (A 0 0 + A 1 1) * μ + 1 = 0 := by rw [hT]; nlinarith only [hprod]
  have hD : diagonalPair r μ hprod = axialDiagonal (traceLength A) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [diagonalPair,WP.Geometry.HyperbolicModel.Axial.diagonal,
        Matrix.SpecialLinearGroup.diag2,
        Matrix.SpecialLinearGroup.diag2n,Matrix.diagonal_apply,r,μ,expandingRoot]
  have hProd : A * upperFrame A = upperFrame A * diagonalPair r μ hprod := by
    apply Subtype.ext
    change A.val * (upperFrame A).val = (upperFrame A).val * (diagonalPair r μ hprod).val
    rw [hF]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upperFrameEntries,diagonalPair,Matrix.mul_apply,Fin.sum_univ_two]
    · field_simp [hu]
      ring
    · ring
    · field_simp [hu]
      nlinarith only [hLam,hdet]
    · nlinarith only [hμ,hdet]
  calc
    A = (A * upperFrame A) * (upperFrame A)⁻¹ := by group
    _ = _ := by rw [hProd,hD]

private theorem upper_regular {A : E → SL₂} {x : E} (hA : Entries A x)
    (hp : 2 < Matrix.trace (A x).val) (hu : (A x) 0 1 ≠ 0) :
    Entries (fun z => upperFrame (A z)) x := by
  have ht := hA.length (by rwa [abs_of_pos (by linarith)])
  have hr : ContDiffAt ℝ 1 (fun z => expandingRoot (A z)) x := (ht.div_const 2).exp
  have hd : ContDiffAt ℝ 1 (fun z => upperFrameDenominator (A z)) x :=
    (hA 0 1).mul ((hr.inv (expandingRoot_pos _).ne').sub hr)
  have hn := upperFrameDenominator_ne _ hp hu
  have hf (i j : Fin 2) : ContDiffAt ℝ 1 (fun z => upperFrameEntries (A z) i j) x := by
    fin_cases i <;> fin_cases j
    · exact (hA 0 1).div hd hn
    · exact hA 0 1
    · exact (hr.sub (hA 0 0)).div hd hn
    · exact (hr.inv (expandingRoot_pos _).ne').sub (hA 0 0)
  intro i j
  apply (hf i j).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne hn] with z hz
  rw [upperFrame,dite_eq_left hz]

private theorem positive_nonzero_upper_frame (A : SL₂) (hA : 2 < Matrix.trace A.val) :
    ∃ P : SL₂, (P⁻¹ * A * P) 0 1 ≠ 0 := by
  obtain ⟨P,hP⟩ := normal_form_of_trace_pos A hA
  let H := parabolicA 1
  refine ⟨P * H⁻¹,?_⟩
  have hPure : P⁻¹ * A * P = axialDiagonal (traceLength A) := by
    calc
      _ = P⁻¹ * (P * axialDiagonal (traceLength A) * P⁻¹) * P :=
        congrArg (fun R : SL₂ => P⁻¹ * R * P) hP
      _ = _ := by group
  have he : (P*H⁻¹)⁻¹ * A * (P*H⁻¹) = H * axialDiagonal (traceLength A) * H⁻¹ := by
    calc
      _ = H * (P⁻¹ * A * P) * H⁻¹ := by group
      _ = _ := by rw [hPure]
  rw [he,show H⁻¹ = parabolicA (-1) from parabolicA_inv 1]
  have hl := traceLength_pos A (by rwa [abs_of_pos (by linarith)])
  have hePos : 1 < Real.exp (traceLength A / 2) := Real.one_lt_exp_iff.mpr (half_pos hl)
  have hneg : Real.exp (-(traceLength A / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  change ((parabolicA 1 * axialDiagonal (traceLength A) * parabolicA (-1)).val 0 1) ≠ 0
  simp [parabolicA,WP.Geometry.HyperbolicModel.Axial.diagonal,Matrix.SpecialLinearGroup.diag2,
    Matrix.SpecialLinearGroup.diag2n,
    Matrix.diagonal_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  rw [Real.exp_neg] at hneg
  linarith

theorem upper_axial_frame {A : E → SL₂} {s₀ : E}
    (hA : Entries A s₀) (hP : 2 < Matrix.trace (A s₀).val) :
    ∃ C : E → SL₂, Entries C s₀ ∧
      ∀ᶠ s in 𝓝 s₀, 0 < traceLength (A s) ∧
        A s = C s * axialDiagonal (traceLength (A s)) * (C s)⁻¹ := by
  obtain ⟨P,hP₀⟩ := positive_nonzero_upper_frame (A s₀) hP
  let G (s : E) := P⁻¹ * A s * P
  have hG : Entries G s₀ := ((Entries.const _).mul hA).mul (Entries.const _)
  have hTraceEq (s : E) : Matrix.trace (G s).val = Matrix.trace (A s).val := by
    simpa only [G,inv_inv] using trace_conjugate (A s) P⁻¹
  have hPos : 2 < Matrix.trace (G s₀).val := (hTraceEq s₀).symm ▸ hP
  let C (s : E) := P * upperFrame (G s)
  have hC : Entries C s₀ := (Entries.const _).mul (upper_regular hG hPos hP₀)
  have hTrace := hG.trace.continuousAt
  have hUpper := (hG 0 1).continuousAt
  refine ⟨C,hC,?_⟩
  filter_upwards [hTrace.eventually (lt_mem_nhds hPos),hUpper.eventually_ne hP₀] with s hs hu
  have hL : traceLength (G s) = traceLength (A s) := by
    unfold traceLength
    rw [hTraceEq s]
  have hp : 0 < traceLength (A s) := hL ▸ traceLength_pos _ (by rwa [abs_of_pos (by linarith)])
  refine ⟨hp,?_⟩
  rw [← hL]
  calc
    A s = P * G s * P⁻¹ := by dsimp [G]; group
    _ = P * (upperFrame (G s) * axialDiagonal (traceLength (G s)) * (upperFrame (G s))⁻¹) * P⁻¹ :=
      congrArg (fun R : SL₂ => P * R * P⁻¹) (upperFrame_conjugates _ hs hu)
    _ = _ := by dsimp only [C]; group

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
