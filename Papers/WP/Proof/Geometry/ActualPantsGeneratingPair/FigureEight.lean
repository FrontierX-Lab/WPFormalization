import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Primitives

/-! The opposite-orientation product of the two actual cusp words.
The free-group certificate and the SL trace apply to the same deck element. -/
noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.PantsGeneratingPair

open WP.V5.Task2.CriticalMoving WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.FunnelCuffProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.FunnelWordProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.HyperbolicPacking Set

/-- In the marking with oriented peripheral relation `A * B * C = 1`,
the two-cusp figure-eight is the word `A⁻¹ * B`. -/
def figureEightWord : FreeGroup Bool := (FreeGroup.of true)⁻¹ * FreeGroup.of false

def figureEightMatrix (w : ℝ) : SL(2, ℝ) := (parabolicA w)⁻¹ * parabolicB w

lemma sourceHom_figureEightWord (w : ℝ) :
    sourceHom w figureEightWord = figureEightMatrix w := by
  rw [figureEightWord, map_mul, map_inv]
  unfold sourceHom
  rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  rfl

lemma figureEight_word_primitive :
    figureEightWord ≠ 1 ∧ ∀ (b : FreeGroup Bool) (m : ℕ), 2 ≤ m →
      b ^ m ≠ figureEightWord := by
  apply unit_exponent_primitive (exponentSum false)
  unfold figureEightWord exponentSum
  rw [map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    toAdd_mul, toAdd_inv]
  norm_num

lemma figureEight_trace (w : ℝ) :
    Matrix.trace (figureEightMatrix w).val = 2 + w ^ 2 := by
  rw [figureEightMatrix, ← zpow_neg_one, parabolicA_zpow, Int.cast_neg, Int.cast_one, neg_one_mul]
  change Matrix.trace ((!![1, -w; 0, 1]) *
    (!![1, 0; -w, 1]) : Matrix (Fin 2) (Fin 2) ℝ) = _
  norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem figureEight_hyperbolic (w : ℝ) (hw : 2 < w) :
    2 < |Matrix.trace (figureEightMatrix w).val| := by
  rw [figureEight_trace, abs_of_pos (by positivity)]
  nlinarith

theorem figureEight_actual_psl_primitive (w : ℝ) (hw : 2 < w) :
    IsPrimitiveIn (parabolicSurfaceGroup w hw).val.group
      (QuotientGroup.mk (figureEightMatrix w) : PSL2) := by
  rw [parabolicSurfaceGroup_group]
  simpa only [sourcePSLHom, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    sourceHom_figureEightWord] using
    primitive_effective_image (sourcePSLHom w) (sourcePSLHom_injective w hw)
      figureEightWord figureEight_word_primitive

def figureEightElement (w : ℝ) : (sourceHom w).range :=
  ⟨figureEightMatrix w, ⟨figureEightWord, sourceHom_figureEightWord w⟩⟩

lemma figureEightElement_not_proper_power (w : ℝ) (hw : 2 < w) :
    ∀ b : (sourceHom w).range, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ figureEightElement w := by
  intro b m hm he
  obtain ⟨x, hx⟩ := b.property
  apply figureEight_word_primitive.2 x m hm
  apply sourceHom_injective w hw
  calc
    sourceHom w (x ^ m) = (b : SL(2, ℝ)) ^ m := by rw [map_pow, hx]
    _ = figureEightMatrix w := congrArg Subtype.val he
    _ = sourceHom w figureEightWord := (sourceHom_figureEightWord w).symm

/-- The geometric closed orbit associated to the same two actual cusp
generators, with its primitive period and unit-speed lifted axis. -/
def figureEightAxis (w : ℝ) (hw : 2 < w) :
    PrimitiveAxis (DeckGroup (sourceHom w).range) univ := by
  let _ := sourceSLGroup_discrete w hw
  let _ := sourceSLGroup_free w hw
  exact PrimitiveAxisBridge.primitiveAxis (sourceHom w).range (figureEightElement w)
    (figureEight_hyperbolic w hw) (figureEightElement_not_proper_power w hw)

def figureEightClass (w : ℝ) (hw : 2 < w) : Classes.Primitive (sourceHom w).range := by
  let _ := sourceSLGroup_free w hw
  exact Classes.classOf _ (figureEightAxis w hw)

lemma figureEightClass_translationLength (w : ℝ) (hw : 2 < w) :
    let _ := sourceSLGroup_free w hw
    Classes.length _ (figureEightClass w hw) = translationLength (figureEightMatrix w) := by
  let _ := sourceSLGroup_free w hw
  exact Classes.length_classOf _ (figureEightAxis w hw)

lemma source_waist_parameter_sq (s : ℝ) :
    (2 * Real.cosh (s / 4)) ^ 2 = 2 + 2 * Real.cosh (s / 2) := by
  have h := Real.cosh_two_mul (s / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at h
  nlinarith [Real.cosh_sq_sub_sinh_sq (s / 4)]

theorem figureEight_actual_length (s : ℝ) (hs : 0 < s) :
    translationLength (figureEightMatrix (2 * Real.cosh (s / 4))) =
      2 * Real.arcosh (2 + Real.cosh (s / 2)) := by
  rw [translationLength_eq_arcosh _ (figureEight_hyperbolic _
      (source_waist_parameter_gt_two s hs)), figureEight_trace,
    abs_of_pos (by positivity), source_waist_parameter_sq]
  congr 2
  ring

theorem actual_waist_length (s : ℝ) (hs : 0 < s) :
    translationLength (generatingWord (2 * Real.cosh (s / 4)) 1) = s := by
  rw [translationLength_eq_arcosh _
    (generating_word_hyperbolic _ (source_waist_parameter_gt_two s hs) 1 le_rfl),
    generating_word_trace, Nat.cast_one, one_mul, source_waist_parameter_sq]
  have hcosh := Real.cosh_pos (s / 2)
  rw [abs_of_neg (by linarith), show -(2 - (2 + 2 * Real.cosh (s / 2))) / 2 =
    Real.cosh (s / 2) by ring, Real.arcosh_cosh (by linarith : 0 ≤ s / 2)]
  ring

/-- Distinctness in the unoriented catalogue follows from strict length
separation, since the absolute traces differ by four. -/
theorem figureEight_class_ne_waist (s : ℝ) (hs : 0 < s) :
    let w := 2 * Real.cosh (s / 4)
    let hw := source_waist_parameter_gt_two s hs
    figureEightClass w hw ≠ wordClass w hw 1 le_rfl := by
  dsimp only
  let w := 2 * Real.cosh (s / 4)
  have hw : 2 < w := source_waist_parameter_gt_two s hs
  let _ := sourceSLGroup_free w hw
  intro he
  have hl := congrArg (Classes.length (sourceHom w).range) he
  rw [figureEightClass_translationLength, wordClass_length] at hl
  dsimp only [w] at hl
  rw [figureEight_actual_length s hs, actual_waist_length s hs] at hl
  have hc := Real.cosh_pos (s / 2)
  have ht := (Real.arcosh_lt_arcosh hc (by positivity : 0 < 2 + Real.cosh (s / 2))).mpr
    (by linarith : Real.cosh (s / 2) < 2 + Real.cosh (s / 2))
  rw [Real.arcosh_cosh (by linarith : 0 ≤ s / 2)] at ht
  linarith

end WP.V5.Stage1.PantsGeneratingPair
