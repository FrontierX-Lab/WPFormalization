import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothMarkedPairNormalization
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! A point on any original moving hyperbolic axis has a genuine continuous
local continuation on that same marked word's axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Topology
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.V5.Local WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof

private def expandingRoot (A : SL(2,ℝ)) : ℝ := Real.exp (traceLength A / 2)

private theorem expandingRoot_pos (A : SL(2,ℝ)) : 0 < expandingRoot A := Real.exp_pos _

private theorem expandingRoot_gt_one (A : SL(2,ℝ)) (hA : 2 < Matrix.trace A.val) :
    1 < expandingRoot A :=
  Real.one_lt_exp_iff.mpr (half_pos (traceLength_pos A (by rwa [abs_of_pos (by linarith)])))

private theorem expandingRoot_trace (A : SL(2,ℝ)) (hA : 2 < Matrix.trace A.val) :
    Matrix.trace A.val = expandingRoot A + (expandingRoot A)⁻¹ := by
  have h := cosh_traceLength A (by rwa [abs_of_nonneg (by linarith)])
  rw [Real.cosh_eq,Real.exp_neg,abs_of_nonneg (by linarith)] at h
  dsimp only [expandingRoot]
  linarith

private def upperFrameDenominator (A : SL(2,ℝ)) : ℝ :=
  A 0 1 * ((expandingRoot A)⁻¹ - expandingRoot A)

private def upperFrameEntries (A : SL(2,ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := expandingRoot A
  let d := upperFrameDenominator A
  !![A 0 1/d,A 0 1;(r-A 0 0)/d,r⁻¹-A 0 0]

private def upperFrame (A : SL(2,ℝ)) : SL(2,ℝ) :=
  if hd : upperFrameDenominator A ≠ 0 then
    ⟨upperFrameEntries A,by
      rw [Matrix.det_fin_two]
      change A 0 1 / upperFrameDenominator A * ((expandingRoot A)⁻¹ - A 0 0) -
        A 0 1 * ((expandingRoot A - A 0 0) / upperFrameDenominator A) = 1
      field_simp [hd]
      unfold upperFrameDenominator
      ring⟩
  else 1

private theorem upperFrameDenominator_ne (A : SL(2,ℝ))
    (hA : 2 < Matrix.trace A.val) (hB : A 0 1 ≠ 0) : upperFrameDenominator A ≠ 0 := by
  have hp := expandingRoot_gt_one A hA
  have hi := inv_lt_one_of_one_lt₀ hp
  exact mul_ne_zero hB (sub_ne_zero.mpr (by linarith))

private theorem upperFrame_conjugates (A : SL(2,ℝ))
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
      norm_num [diagonalPair,WP.Geometry.HyperbolicModel.Axial.diagonal,Matrix.SpecialLinearGroup.diag2,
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

private theorem upperFrame_continuousAt {X : Type*} [TopologicalSpace X] {A : X → SL(2,ℝ)} {s₀ : X}
    (hA : ContinuousAt A s₀) (hPos : 2 < Matrix.trace (A s₀).val)
    (hNe : upperFrameDenominator (A s₀) ≠ 0) :
    ContinuousAt (fun s => upperFrame (A s)) s₀ := by
  have hE (i j : Fin 2) : ContinuousAt (fun s => A s i j) s₀ := by
    have h : Continuous (fun C : SL(2,ℝ) => C i j) := by fun_prop
    exact h.continuousAt.comp' hA
  have hT : ContinuousAt (fun s => Matrix.trace (A s).val) s₀ := by
    simp only [Matrix.trace_fin_two]
    exact (hE 0 0).add (hE 1 1)
  have hR : ContinuousAt (fun s => expandingRoot (A s)) s₀ := by
    have hAt : ContinuousAt Real.arcosh (|Matrix.trace (A s₀).val| / 2) := by
      apply Real.continuousOn_arcosh.continuousAt
      apply Ici_mem_nhds
      rw [abs_of_pos (by linarith)]
      linarith
    let a (s : X) := |Matrix.trace (A s).val| / 2
    have hInput : ContinuousAt a s₀ := hT.abs.div_const 2
    have hAr : ContinuousAt (fun s => Real.arcosh (a s)) s₀ :=
      ContinuousAt.comp' (f := a) hAt hInput
    let b (s : X) := 2 * Real.arcosh (a s) / 2
    have hb : ContinuousAt b s₀ :=
      ((continuousAt_const (y := (2 : ℝ))).mul hAr).div_const 2
    exact ContinuousAt.comp' (f := b) Real.continuous_exp.continuousAt hb
  have hD : ContinuousAt (fun s => upperFrameDenominator (A s)) s₀ :=
    (hE 0 1).mul ((hR.inv₀ (expandingRoot_pos _).ne').sub hR)
  have hED (i j : Fin 2) : ContinuousAt (fun s => upperFrameEntries (A s) i j) s₀ := by
    fin_cases i <;> fin_cases j
    · exact (hE 0 1).div hD hNe
    · exact hE 0 1
    · exact (hR.sub (hE 0 0)).div hD hNe
    · exact (hR.inv₀ (expandingRoot_pos _).ne').sub (hE 0 0)
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hC : ContinuousAt (fun s => upperFrameEntries (A s)) s₀ :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hED i j
  apply hC.congr
  filter_upwards [hD.eventually_ne hNe] with s hs
  change upperFrameEntries (A s) = (upperFrame (A s)).val
  unfold upperFrame
  rw [dite_eq_left hs]

private theorem positive_nonzero_upper_frame (A : SL(2,ℝ)) (hA : 2 < Matrix.trace A.val) :
    ∃ P : SL(2,ℝ), (P⁻¹ * A * P) 0 1 ≠ 0 := by
  obtain ⟨P,hP⟩ := normal_form_of_trace_pos A hA
  let H := parabolicA 1
  refine ⟨P * H⁻¹,?_⟩
  have hPure : P⁻¹ * A * P = axialDiagonal (traceLength A) := by
    calc
      _ = P⁻¹ * (P * axialDiagonal (traceLength A) * P⁻¹) * P :=
        congrArg (fun R : SL(2,ℝ) => P⁻¹ * R * P) hP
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
  simp [parabolicA,WP.Geometry.HyperbolicModel.Axial.diagonal,Matrix.SpecialLinearGroup.diag2,Matrix.SpecialLinearGroup.diag2n,
    Matrix.diagonal_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Real.exp_neg]
  rw [Real.exp_neg] at hneg
  linarith

/-- A continuous local frame normalizes a moving positive-trace axial matrix
to its oriented positive diagonal form. -/
theorem positive_axial_frame_continuous_locally {X : Type*} [TopologicalSpace X]
    {A : X → SL(2,ℝ)} {s₀ : X}
    (hA : ContinuousAt A s₀) (hP : 2 < Matrix.trace (A s₀).val) :
    ∃ C : X → SL(2,ℝ), ContinuousAt C s₀ ∧
      ∀ᶠ s in 𝓝 s₀, 0 < traceLength (A s) ∧
        A s = C s * axialDiagonal (traceLength (A s)) * (C s)⁻¹ := by
  obtain ⟨P,hP₀⟩ := positive_nonzero_upper_frame (A s₀) hP
  let G (s : X) := P⁻¹ * A s * P
  have hG : ContinuousAt G s₀ := (continuousAt_const.mul hA).mul continuousAt_const
  have hTraceEq (s : X) : Matrix.trace (G s).val = Matrix.trace (A s).val := by
    simpa only [G,inv_inv] using trace_conjugate (A s) P⁻¹
  have hPos : 2 < Matrix.trace (G s₀).val := (hTraceEq s₀).symm ▸ hP
  let C (s : X) := P * upperFrame (G s)
  have hC : ContinuousAt C s₀ :=
    continuousAt_const.mul (upperFrame_continuousAt hG hPos (upperFrameDenominator_ne _ hPos hP₀))
  have hTrace : ContinuousAt (fun s => Matrix.trace (G s).val) s₀ := by
    have hM : Continuous (fun A : SL(2,ℝ) => Matrix.trace A.val) := by
      unfold Matrix.trace
      fun_prop
    exact hM.continuousAt.comp' hG
  have hUpper : ContinuousAt (fun s => G s 0 1) s₀ := by
    have hc : Continuous (fun A : SL(2,ℝ) => A 0 1) := by fun_prop
    exact hc.continuousAt.comp' hG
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
      congrArg (fun R : SL(2,ℝ) => P * R * P⁻¹) (upperFrame_conjugates _ hs hu)
    _ = _ := by dsimp only [C]; group


/-- On an actual open parameter neighborhood, the same moving positive
axial frame is continuous at every parameter in the neighborhood. -/
theorem positive_axial_frame_continuousOn_open {X : Type*} [TopologicalSpace X]
    {A : X → SL(2, ℝ)} {s₀ : X} (hA : Continuous A)
    (hP : 2 < Matrix.trace (A s₀).val) :
    ∃ (U : Set X) (C : X → SL(2, ℝ)), IsOpen U ∧ s₀ ∈ U ∧ ContinuousOn C U ∧
      ∀ s ∈ U, 0 < traceLength (A s) ∧
        A s = C s * axialDiagonal (traceLength (A s)) * (C s)⁻¹ := by
  obtain ⟨P, hP₀⟩ := positive_nonzero_upper_frame (A s₀) hP
  let G (s : X) := P⁻¹ * A s * P
  have hG : Continuous G := (continuous_const.mul hA).mul continuous_const
  have hTraceEq (s : X) : Matrix.trace (G s).val = Matrix.trace (A s).val := by
    simpa only [G, inv_inv] using trace_conjugate (A s) P⁻¹
  let U := {s : X | 2 < Matrix.trace (G s).val} ∩ {s : X | G s 0 1 ≠ 0}
  let C (s : X) := P * upperFrame (G s)
  have ht : Continuous (fun s => Matrix.trace (G s).val) := by
    have h : Continuous (fun B : SL(2, ℝ) => Matrix.trace B.val) := by
      unfold Matrix.trace
      fun_prop
    exact h.comp hG
  have hu : Continuous (fun s => G s 0 1) := by
    have h : Continuous (fun B : SL(2, ℝ) => B 0 1) := by fun_prop
    exact h.comp hG
  have hOpen : IsOpen U := (isOpen_lt continuous_const ht).inter
    ((isOpen_ne : IsOpen {r : ℝ | r ≠ 0}).preimage hu)
  have hBaseTrace : 2 < Matrix.trace (G s₀).val := by rwa [hTraceEq s₀]
  have hIn : s₀ ∈ U := ⟨hBaseTrace, hP₀⟩
  refine ⟨U, C, hOpen, hIn, fun s hs => ?_, fun s hs => ?_⟩
  · exact (continuousAt_const.mul (upperFrame_continuousAt hG.continuousAt hs.1
      (upperFrameDenominator_ne _ hs.1 hs.2))).continuousWithinAt
  · have hLT : traceLength (G s) = traceLength (A s) := by
      unfold traceLength
      rw [hTraceEq s]
    have hp : 0 < traceLength (G s) := traceLength_pos _ (by
      have hs' : 2 < Matrix.trace (G s).val := hs.1
      rwa [abs_of_pos (by linarith only [hs'])])
    refine ⟨hLT ▸ hp, ?_⟩
    rw [← hLT]
    calc
      A s = P * G s * P⁻¹ := by dsimp [G]; group
      _ = P * (upperFrame (G s) * axialDiagonal (traceLength (G s)) *
          (upperFrame (G s))⁻¹) * P⁻¹ :=
        congrArg (fun Q : SL(2, ℝ) => P * Q * P⁻¹) (upperFrame_conjugates _ hs.1 hs.2)
      _ = _ := by dsimp only [C]; group

private theorem positive_axial_point_continues {X : Type*} [TopologicalSpace X] {A : X → SL(2,ℝ)} {s₀ : X}
    (hA : ContinuousAt A s₀) (hP : 2 < Matrix.trace (A s₀).val)
    (z : ℍ) (hz : z ∈ axisSet (QuotientGroup.mk (A s₀))) :
    ∃ f : X → ℍ, ContinuousAt f s₀ ∧ f s₀ = z ∧
      (∀ᶠ s in 𝓝 s₀, IsAxial (QuotientGroup.mk (A s)) ∧ f s ∈ axisSet (QuotientGroup.mk (A s))) := by
  obtain ⟨C,hC,hF⟩ := positive_axial_frame_continuous_locally hA hP
  have hEq (s : X) (hp : 0 < traceLength (A s))
      (hF : A s = C s * axialDiagonal (traceLength (A s)) * (C s)⁻¹) :
      axisSet (QuotientGroup.mk (A s)) = range (conjugateAxis (C s)) := by
    apply axisSet_eq_range _ _ (isometry_conjugateAxis (C s)) _ hp
    intro t
    change A s • conjugateAxis (C s) t = conjugateAxis (C s) (t + traceLength (A s))
    calc
      A s • conjugateAxis (C s) t =
          (C s * axialDiagonal (traceLength (A s)) * (C s)⁻¹) • conjugateAxis (C s) t :=
        congrArg (fun a : SL(2, ℝ) => a • conjugateAxis (C s) t) hF
      _ = _ := conjugate_axis _ _ _
  have hF₀ := hF.self_of_nhds
  rw [hEq s₀ hF₀.1 hF₀.2] at hz
  obtain ⟨t,ht⟩ := hz
  let f (s : X) := conjugateAxis (C s) t
  have hf : ContinuousAt f s₀ := hC.smul continuousAt_const
  refine ⟨f,hf,ht,?_⟩
  have hTrace : Continuous (fun A : SL(2,ℝ) => Matrix.trace A.val) := by
    unfold Matrix.trace
    fun_prop
  filter_upwards [hF,(hTrace.continuousAt.comp' hA).eventually (lt_mem_nhds hP)] with s hs hTr
  refine ⟨(isAxial_mk_iff _).mpr (by rwa [abs_of_pos (by linarith)]),?_⟩
  rw [hEq s hs.1 hs.2]
  exact mem_range_self t

theorem axial_point_continuous_local_in_family {X : Type*} [TopologicalSpace X] {A : X → SL(2,ℝ)} {s₀ : X}
    (hA : ContinuousAt A s₀) (hAx : IsAxial (QuotientGroup.mk (A s₀))) (z : ℍ)
    (hz : z ∈ axisSet (QuotientGroup.mk (A s₀))) :
    ∃ f : X → ℍ, ContinuousAt f s₀ ∧ f s₀ = z ∧
      (∀ᶠ s in 𝓝 s₀, IsAxial (QuotientGroup.mk (A s)) ∧ f s ∈ axisSet (QuotientGroup.mk (A s))) := by
  have hTrace := (isAxial_mk_iff _).mp hAx
  rcases lt_or_ge 0 (Matrix.trace (A s₀).val) with h | h
  · exact positive_axial_point_continues hA (by rwa [abs_of_pos h] at hTrace) z hz
  · let D (s : X) := -A s
    have hD : ContinuousAt D s₀ := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      exact (continuous_subtype_val.continuousAt.comp' hA).neg
    have hDT : 2 < Matrix.trace (D s₀).val := by
      change 2 < Matrix.trace (-(A s₀).val)
      rw [Matrix.trace_neg]
      exact lt_of_lt_of_le hTrace (by rw [abs_of_nonpos h])
    have hEq (s : X) : (QuotientGroup.mk (D s) : PSL2) = QuotientGroup.mk (A s) :=
      projective_class_neg_eq (A s)
    obtain ⟨f,hf,hfz,hEnd⟩ := positive_axial_point_continues hD hDT z (by rw [hEq]; exact hz)
    exact ⟨f,hf,hfz,hEnd.mono (fun s hs => by simpa only [hEq] using hs)⟩

theorem axial_point_continuous_local {A : ℝ → SL(2,ℝ)} {s₀ : ℝ}
    (hA : ContinuousAt A s₀) (hAx : IsAxial (QuotientGroup.mk (A s₀))) (z : ℍ)
    (hz : z ∈ axisSet (QuotientGroup.mk (A s₀))) :
    ∃ f : ℝ → ℍ, ContinuousAt f s₀ ∧ f s₀ = z ∧
      (∀ᶠ s in 𝓝 s₀, IsAxial (QuotientGroup.mk (A s)) ∧ f s ∈ axisSet (QuotientGroup.mk (A s))) := by
  exact axial_point_continuous_local_in_family hA hAx z hz

#print axioms axial_point_continuous_local_in_family
#print axioms axial_point_continuous_local

end WP.V5.Stage1.MarkedPantsFamilyProposal
