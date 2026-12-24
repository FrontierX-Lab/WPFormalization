import Papers.WP.Proof.Geometry.MarkedParabolicPants.RepresentationDefinitions
import Papers.WP.Proof.Spectral.Funnel.PairNormalization.TwoParabolicNormalization
import Papers.WP.Proof.Spectral.Funnel.PingPong.FreeParabolicRepresentation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smoothly chosen normalizing frame for the exact ordered positive-cusp
matrix families. The supplied cusp framing fixes the orientations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof WP.V5.Spectral.FunnelPingPongProof

/-- Smoothness of the actual four matrix entries on the original parameter set. -/
abbrev SmoothMatrixEntries (I : Set ℝ) (A : ℝ → SL(2,ℝ)) : Prop :=
  ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => A s i j) I

theorem SmoothMatrixEntries.mul {I : Set ℝ} {A B : ℝ → SL(2,ℝ)}
    (hA : SmoothMatrixEntries I A) (hB : SmoothMatrixEntries I B) :
    SmoothMatrixEntries I (fun s => A s * B s) := by
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

theorem SmoothMatrixEntries.inv {I : Set ℝ} {A : ℝ → SL(2,ℝ)}
    (hA : SmoothMatrixEntries I A) : SmoothMatrixEntries I (fun s => (A s)⁻¹) := by
  intro i j
  fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  · exact hA 1 1
  · exact (hA 0 1).neg
  · exact (hA 1 0).neg
  · exact hA 0 0

theorem SmoothMatrixEntries.trace {I : Set ℝ} {A : ℝ → SL(2,ℝ)}
    (hA : SmoothMatrixEntries I A) : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Matrix.trace (A s).val) I := by
  simp only [Matrix.trace_fin_two]
  exact (hA 0 0).add (hA 1 1)

private def smoothPositiveDilation (w : ℝ) : SL(2,ℝ) :=
  let r := Real.exp (Real.log w / 2)
  diagonalPair r r⁻¹ (mul_inv_cancel₀ (Real.exp_pos _).ne')

private theorem smoothPositiveDilation_entries {I : Set ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w I) (hpos : ∀ s ∈ I, 0 < w s) :
    SmoothMatrixEntries I (fun s => smoothPositiveDilation (w s)) := by
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Real.exp (Real.log (w s) / 2)) I :=
    ((hw.log fun s hs => (hpos s hs).ne').div_const 2).exp
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun s => (Real.exp (Real.log (w s) / 2))⁻¹) I :=
    hr.inv fun _ _ => (Real.exp_pos _).ne'
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [smoothPositiveDilation,diagonalPair]
  · exact hr
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact hinv

private theorem dilation_exp_square (w : ℝ) (hw : 0 < w) :
    (Real.exp (Real.log w / 2))^2 = w := by
  rw [pow_two,← Real.exp_add,show Real.log w / 2 + Real.log w / 2 = Real.log w by ring,Real.exp_log hw]

/-- The normalized width determined by the physical ordered product trace. -/
def markedPairWidth (X Y : SL(2,ℝ)) : ℝ := Real.sqrt (2 - Matrix.trace (X*Y).val)

theorem markedPairWidth_gt_two {X Y : SL(2,ℝ)} (h : Matrix.trace (X*Y).val < -2) :
    2 < markedPairWidth X Y := by
  unfold markedPairWidth
  exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr (by linarith)

theorem markedPairWidth_smooth {I : Set ℝ} {X Y : ℝ → SL(2,ℝ)}
    (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y)
    (h : ∀ s ∈ I, Matrix.trace (X s * Y s).val < -2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s => markedPairWidth (X s) (Y s)) I :=
  (contDiffOn_const.sub (hX.mul hY).trace).sqrt (fun s hs => by linarith [h s hs])

/-- One explicit simultaneous conjugator, varying with the supplied first
physical frame and the actual matrix coefficients. -/
def normalizedMarkedPairFrame (X Y P : SL(2,ℝ)) : SL(2,ℝ) :=
  let Z := inFrame P Y
  smoothPositiveDilation (markedPairWidth X Y) *
    parabolicA ((1 - Z 0 0) / Z 1 0) * P⁻¹

private theorem inFrame_product_trace (X Y P : SL(2,ℝ))
    (hX : inFrame P X = unipotent 1) :
    Matrix.trace (parabolicA 1 * inFrame P Y).val = Matrix.trace (X*Y).val := by
  rw [show parabolicA 1 = unipotent 1 from rfl,← hX]
  change Matrix.trace ((P⁻¹ * X * P) * (P⁻¹ * Y * P)).val = _
  rw [show (P⁻¹ * X * P) * (P⁻¹ * Y * P) = P⁻¹ * (X * Y) * (P⁻¹)⁻¹ by group]
  exact trace_conjugate (X * Y) P⁻¹

private theorem second_lower_entry (X Y P Q : SL(2,ℝ))
    (hX : inFrame P X = unipotent 1) (hY : inFrame Q Y = unipotent 1) :
    inFrame P Y 1 0 = Matrix.trace (X*Y).val - 2 := by
  have htrY : Matrix.trace Y.val = 2 := by
    have he : Matrix.trace (inFrame Q Y).val = Matrix.trace Y.val := by
      have h := trace_conjugate Y Q⁻¹
      rw [inv_inv] at h
      exact h
    rw [hY] at he
    exact he.symm.trans (by norm_num [unipotent,Matrix.trace_fin_two])
  have hZ : Matrix.trace (inFrame P Y).val = 2 := by
    have he : Matrix.trace (inFrame P Y).val = Matrix.trace Y.val := by
      have h := trace_conjugate Y P⁻¹
      rw [inv_inv] at h
      exact h
    exact he.trans htrY
  have h := inFrame_product_trace X Y P hX
  rw [trace_A_partner,hZ,one_mul] at h
  linarith

theorem normalized_marked_pair_frame_smooth {I : Set ℝ} {X Y P Q : ℝ → SL(2,ℝ)}
    (hX : SmoothMatrixEntries I X) (hY : SmoothMatrixEntries I Y) (hP : SmoothMatrixEntries I P)
    (hXF : ∀ s ∈ I, inFrame (P s) (X s) = unipotent 1)
    (hYF : ∀ s ∈ I, inFrame (Q s) (Y s) = unipotent 1)
    (hTr : ∀ s ∈ I, Matrix.trace (X s * Y s).val < -2) :
    SmoothMatrixEntries I (fun s => normalizedMarkedPairFrame (X s) (Y s) (P s)) := by
  have hWpos s hs : 0 < markedPairWidth (X s) (Y s) :=
    (by norm_num : (0 : ℝ) < 2).trans (markedPairWidth_gt_two (hTr s hs))
  have hZ : SmoothMatrixEntries I (fun s => inFrame (P s) (Y s)) := (hP.inv.mul hY).mul hP
  have hn (s : ℝ) (hs : s ∈ I) : inFrame (P s) (Y s) 1 0 ≠ 0 := by
    rw [second_lower_entry _ _ _ _ (hXF s hs) (hYF s hs)]
    linarith [hTr s hs]
  have hT : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun s => (1 - inFrame (P s) (Y s) 0 0) / inFrame (P s) (Y s) 1 0) I :=
    (contDiffOn_const.sub (hZ 0 0)).div (hZ 1 0) hn
  have hA : SmoothMatrixEntries I
      (fun s => parabolicA ((1 - inFrame (P s) (Y s) 0 0) / inFrame (P s) (Y s) 1 0)) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact hT
    · exact contDiffOn_const
    · exact contDiffOn_const
  exact ((smoothPositiveDilation_entries (markedPairWidth_smooth hX hY hTr) hWpos).mul hA).mul hP.inv

theorem normalized_marked_pair_frame_conjugates (X Y P Q : SL(2,ℝ))
    (hX : inFrame P X = unipotent 1) (hY : inFrame Q Y = unipotent 1)
    (hTr : Matrix.trace (X*Y).val < -2) :
    let w := markedPairWidth X Y
    let C := normalizedMarkedPairFrame X Y P
    ∀ g : FreeGroup Bool, C * pairRepresentation X Y g * C⁻¹ = sourceHom w g := by
  let w := markedPairWidth X Y
  have hw : 0 < w := (by norm_num : (0 : ℝ) < 2).trans (markedPairWidth_gt_two hTr)
  let r := Real.exp (Real.log w / 2)
  have hr : r ≠ 0 := (Real.exp_pos _).ne'
  have hr2 : r ^ 2 = w := dilation_exp_square w hw
  let D := smoothPositiveDilation w
  let Z := inFrame P Y
  let H := parabolicA ((1 - Z 0 0) / Z 1 0)
  let C := normalizedMarkedPairFrame X Y P
  have hC : C = D * H * P⁻¹ := rfl
  have hZt : Matrix.trace Z.val = 2 := by
    have hQ := trace_conjugate Y Q⁻¹
    rw [inv_inv] at hQ
    change Matrix.trace (inFrame Q Y).val = Matrix.trace Y.val at hQ
    rw [hY] at hQ
    have hP := trace_conjugate Y P⁻¹
    rw [inv_inv] at hP
    change Matrix.trace Z.val = Matrix.trace Y.val at hP
    exact hP.trans (hQ.symm.trans (by norm_num [unipotent,Matrix.trace_fin_two]))
  have hZc : Z 1 0 = -w^2 := by
    have hw2 : w^2 = 2 - Matrix.trace (X*Y).val := Real.sq_sqrt (by linarith)
    rw [hw2]
    have h := second_lower_entry X Y P Q hX hY
    change Z 1 0 = _ at h
    linarith
  have hn : Z 1 0 ≠ 0 := by rw [hZc]; exact neg_ne_zero.mpr (pow_ne_zero _ hw.ne')
  have hCX : C * X * C⁻¹ = parabolicA w := by
    calc
      C * X * C⁻¹ = D * (H * (inFrame P X) * H⁻¹) * D⁻¹ := by rw [hC,inFrame]; group
      _ = D * parabolicA 1 * D⁻¹ := by rw [hX,← show parabolicA 1 = unipotent 1 from rfl,horizontal_conjugate_A]
      _ = parabolicA (r^2*1) := dilation_conjugate_A r hr 1
      _ = _ := by rw [hr2,mul_one]
  have hCY : C * Y * C⁻¹ = parabolicB w := by
    calc
      C * Y * C⁻¹ = D * (H * Z * H⁻¹) * D⁻¹ := by rw [hC]; dsimp only [Z,inFrame]; group
      _ = D * parabolicB (-(Z 1 0)) * D⁻¹ := by rw [normalize_parabolic_partner Z hZt hn]
      _ = parabolicB (-(Z 1 0)/r^2) := dilation_conjugate_B r hr _
      _ = _ := by rw [hZc,neg_neg,hr2,pow_two,mul_div_cancel_right₀ _ hw.ne']
  dsimp only
  have he : ((MulAut.conj C).toMonoidHom.comp (pairRepresentation X Y)) = sourceHom w := by
    apply FreeGroup.ext_hom
    intro b
    cases b
    · change (MulAut.conj C) ((pairRepresentation X Y) (FreeGroup.of false)) =
        sourceHom w (FreeGroup.of false)
      unfold pairRepresentation sourceHom
      rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
      exact hCY
    · change (MulAut.conj C) ((pairRepresentation X Y) (FreeGroup.of true)) =
        sourceHom w (FreeGroup.of true)
      unfold pairRepresentation sourceHom
      rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
      exact hCX
  intro g
  exact DFunLike.congr_fun he g

#print axioms normalized_marked_pair_frame_smooth
#print axioms normalized_marked_pair_frame_conjugates

end WP.V5.Stage1.MarkedPantsFamilyProposal
