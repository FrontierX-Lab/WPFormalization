import Papers.WP.Proof.Geometry.ActualPantsMarkedReflectionDeck
import Mathlib.Topology.Algebra.Group.Matrix

/-! The prescribed pants matrices are the actual semicircle reflection
products, chosen continuously in all three prescribed lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Set
open scoped Matrix MatrixGroups UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem continuous_prescribed_pants_radii {T : Type*} [TopologicalSpace T]
    {L₀ L₁ L₂ : T → ℝ} (h₀ : Continuous L₀) (h₁ : Continuous L₁) (h₂ : Continuous L₂) :
    Continuous (fun t => prescribedPantsInnerRadius (L₀ t)) ∧
      Continuous (fun t => prescribedPantsOuterRadius (L₀ t)) ∧
      Continuous (fun t => prescribedPantsThirdRadius (L₀ t) (L₁ t) (L₂ t)) ∧
      Continuous (fun t => prescribedPantsThirdCenter (L₀ t) (L₁ t) (L₂ t)) := by
  have hInner : Continuous (fun t => prescribedPantsInnerRadius (L₀ t)) := by
    unfold prescribedPantsInnerRadius
    fun_prop
  have hOuter : Continuous (fun t => prescribedPantsOuterRadius (L₀ t)) := by
    unfold prescribedPantsOuterRadius
    fun_prop
  have hRadius : Continuous (fun t => prescribedPantsThirdRadius (L₀ t) (L₁ t) (L₂ t)) := by
    unfold prescribedPantsThirdRadius
    apply ((hOuter.pow 2).sub (hInner.pow 2)).div
    · fun_prop
    · intro t
      unfold prescribedPantsInnerRadius prescribedPantsOuterRadius
      positivity
  refine ⟨hInner, hOuter, hRadius, ?_⟩
  unfold prescribedPantsThirdCenter
  exact Real.continuous_sqrt.comp (((hRadius.pow 2).add (hInner.pow 2)).add
    (((continuous_const.mul hRadius).mul hInner).mul
      (Real.continuous_cosh.comp (h₁.div_const 2))))

private theorem continuous_semicircleReflectionPair_family {T : Type*} [TopologicalSpace T]
    {a b R S : T → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hR : Continuous R) (hS : Continuous S) (hNR : ∀ t, R t ≠ 0) (hNS : ∀ t, S t ≠ 0) :
    Continuous (fun t => semicircleReflectionPair (a t) (b t) (R t) (S t) (hNR t) (hNS t)) := by
  have hM (c U : T → ℝ) (hc : Continuous c) (hU : Continuous U) (hn : ∀ t, U t ≠ 0) :
      Continuous (fun t => (U t)⁻¹ • (!![c t, U t ^ 2 - c t ^ 2; 1, -c t] :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
    apply (hU.inv₀ hn).smul
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j
    · exact hc
    · exact (hU.pow 2).sub (hc.pow 2)
    · exact continuous_const
    · exact hc.neg
  apply continuous_induced_rng.mpr
  exact (hM a R ha hR hNR).mul (hM b S hb hS hNS)

/-- The physical length vectors for which the chosen first chamber side is
a genuine positive cuff. The other two sides may be cusps. -/
abbrev PrescribedPantsPositiveFirstLengths :=
  {L : Fin 3 → ℝ // 0 < L 0 ∧ 0 ≤ L 1 ∧ 0 ≤ L 2}

local notation "PantsLengths" => PrescribedPantsPositiveFirstLengths

private def pantsInner (L : PantsLengths) : ℝ := prescribedPantsInnerRadius (L.val 0)
private def pantsOuter (L : PantsLengths) : ℝ := prescribedPantsOuterRadius (L.val 0)
private def pantsThird (L : PantsLengths) : ℝ :=
  prescribedPantsThirdRadius (L.val 0) (L.val 1) (L.val 2)
private def pantsCenter (L : PantsLengths) : ℝ :=
  prescribedPantsThirdCenter (L.val 0) (L.val 1) (L.val 2)

private theorem pantsInner_pos (L : PantsLengths) : 0 < pantsInner L := Real.exp_pos _
private theorem pantsOuter_pos (L : PantsLengths) : 0 < pantsOuter L := Real.exp_pos _

private theorem pantsThird_pos (L : PantsLengths) : 0 < pantsThird L := by
  obtain ⟨_, _, h, _⟩ := prescribed_semicircle_reflection_pants_lengths
    (L.val 0) (L.val 1) (L.val 2) L.property.1 L.property.2.1 L.property.2.2
  exact h

/-- The actual three adjacent mirror products in their fixed physical frames. -/
def continuousPrescribedPantsMirrorPairs (L : PantsLengths) : Fin 3 → SL(2, ℝ) :=
  prescribedPantsMirrorPairs (pantsInner L) (pantsOuter L) (pantsThird L) (pantsCenter L)
    (pantsInner_pos L) (pantsOuter_pos L) (pantsThird_pos L)

private theorem continuous_SL_neg : Continuous (fun M : SL(2, ℝ) => -M) := by
  apply continuous_induced_rng.mpr
  exact continuous_subtype_val.neg

theorem continuous_continuousPrescribedPantsMirrorPairs :
    Continuous continuousPrescribedPantsMirrorPairs := by
  have hL (j : Fin 3) : Continuous fun L : PantsLengths => L.val j :=
    (continuous_apply j).comp continuous_subtype_val
  obtain ⟨hI, hO, hR, hX⟩ := continuous_prescribed_pants_radii (hL 0) (hL 1) (hL 2)
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_SL_neg.comp (continuous_semicircleReflectionPair_family
      continuous_const continuous_const hI hO
        (fun L => (pantsInner_pos L).ne') (fun L => (pantsOuter_pos L).ne'))
  · exact continuous_semicircleReflectionPair_family continuous_const hX hI hR
      (fun L => (pantsInner_pos L).ne') (fun L => (pantsThird_pos L).ne')
  · exact continuous_SL_neg.comp (continuous_semicircleReflectionPair_family
      hX continuous_const hR hO (fun L => (pantsThird_pos L).ne') (fun L => (pantsOuter_pos L).ne'))

/-- Literal continuously varying free-group generators used by the
original even reflection chamber marking. -/
def continuousPrescribedPantsWord (L : PantsLengths) : FreeGroup Bool →* SL(2, ℝ) :=
  FreeGroup.lift fun b =>
    if b then (continuousPrescribedPantsMirrorPairs L 1)⁻¹
    else (continuousPrescribedPantsMirrorPairs L 0)⁻¹

theorem continuous_continuousPrescribedPantsWord (w : FreeGroup Bool) :
    Continuous fun L => continuousPrescribedPantsWord L w := by
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one] using (continuous_const : Continuous (fun _ : PantsLengths =>
      (1 : SL(2, ℝ))))
  | of b =>
    cases b
    · have h : Continuous (fun L : PantsLengths => (continuousPrescribedPantsMirrorPairs L 0)⁻¹) :=
        continuous_inv.comp
          ((continuous_apply 0).comp continuous_continuousPrescribedPantsMirrorPairs)
      simpa [continuousPrescribedPantsWord] using h
    · have h : Continuous (fun L : PantsLengths => (continuousPrescribedPantsMirrorPairs L 1)⁻¹) :=
        continuous_inv.comp
          ((continuous_apply 1).comp continuous_continuousPrescribedPantsMirrorPairs)
      simpa [continuousPrescribedPantsWord] using h
  | inv_of b hb =>
    have h : Continuous (fun L => (continuousPrescribedPantsWord L (FreeGroup.of b))⁻¹) :=
      continuous_inv.comp hb
    simpa only [map_inv] using h
  | mul w u hw hu =>
    have h : Continuous (fun L => continuousPrescribedPantsWord L w *
        continuousPrescribedPantsWord L u) := continuous_mul.comp (hw.prodMk hu)
    simpa only [map_mul] using h

/-- The continuous free words are exactly the original marked chamber
realization, with the same signed endpoint deck matrices and traces. -/
theorem actual_continuous_prescribed_pants_word_realization (L : PantsLengths) :
    ∃ (Γ : Subgroup SL(2, ℝ)) (f : FreeGroup Bool ≃* Γ),
      DiscreteTopology Γ ∧ IsCancelSMul Γ ℍ ∧ ProperSMul Γ ℍ ∧
      (∀ w, (f w).val = continuousPrescribedPantsWord L w) ∧
      ∀ i : Fin 3, (f (prescribedPantsEndWords i)).val = continuousPrescribedPantsMirrorPairs L i ∧
        |Matrix.trace (f (prescribedPantsEndWords i)).val.val| =
          2 * Real.cosh (L.val i / 2) := by
  have hData := prescribed_semicircle_reflection_pants_lengths
    (L.val 0) (L.val 1) (L.val 2) L.property.1 L.property.2.1 L.property.2.2
  obtain ⟨hI, hO, hR, hRing, hIn, hOut, _, _, hT0, hT1, hT2⟩ := hData
  let P := prescribedPantsMirrorFrames (pantsInner L) (pantsOuter L) (pantsThird L) (pantsCenter L)
    (pantsInner_pos L) (pantsOuter_pos L) (pantsThird_pos L)
  let A := continuousPrescribedPantsMirrorPairs L
  have hDisjoint := prescribedPantsMirrorFrames_disjoint _ _ _ _
    (pantsInner_pos L) (pantsOuter_pos L) (pantsThird_pos L) hRing hIn hOut
  obtain ⟨o, ho⟩ := prescribedPantsMirrorFrames_nonempty _ _ _ _
    (pantsInner_pos L) (pantsOuter_pos L) (pantsThird_pos L) hRing hIn
  obtain ⟨hA₀, hA₁, hA₂⟩ := prescribedPantsMirrorPairs_readout _ _ _ _
    (pantsInner_pos L) (pantsOuter_pos L) (pantsThird_pos L)
  obtain ⟨f, hf⟩ := prescribed_pants_marking_of_mirror_pairs P o ho hDisjoint A hA₀ hA₁ hA₂
  obtain ⟨hD, hF, hP⟩ := finiteReflectionChamberEvenGroup_geometry P hDisjoint o ho
  refine ⟨_, f, hD, hF, hP, ?_, ?_⟩
  · let ev := (finiteReflectionChamberEvenGroup P o ho).subtype.comp f.toMonoidHom
    have h : ev = continuousPrescribedPantsWord L := by
      apply FreeGroup.ext_hom
      intro b
      cases b
      · have h0 := hf 0
        change (f ((FreeGroup.of false)⁻¹)).val = A 0 at h0
        rw [map_inv, Subgroup.coe_inv] at h0
        change (f (FreeGroup.of false)).val = _
        rw [continuousPrescribedPantsWord, FreeGroup.lift_apply_of, ite_eq_right Bool.false_ne_true]
        change (f (FreeGroup.of false)).val = (A 0)⁻¹
        rw [← h0, inv_inv]
      · have h1 := hf 1
        change (f ((FreeGroup.of true)⁻¹)).val = A 1 at h1
        rw [map_inv, Subgroup.coe_inv] at h1
        change (f (FreeGroup.of true)).val = _
        rw [continuousPrescribedPantsWord, FreeGroup.lift_apply_of, ite_eq_left rfl]
        change (f (FreeGroup.of true)).val = (A 1)⁻¹
        rw [← h1, inv_inv]
    intro w
    exact DFunLike.congr_fun h w
  · intro i
    refine ⟨hf i, ?_⟩
    rw [hf]
    fin_cases i
    · change |Matrix.trace (-semicircleReflectionPair 0 0 (pantsInner L) (pantsOuter L)
        (pantsInner_pos L).ne' (pantsOuter_pos L).ne').val| = 2 * Real.cosh (L.val 0 / 2)
      simpa only [pantsInner, pantsOuter, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg,
        abs_neg] using hT0
    · exact hT1
    · change |Matrix.trace (-semicircleReflectionPair (pantsCenter L) 0 (pantsThird L)
        (pantsOuter L) (pantsThird_pos L).ne' (pantsOuter_pos L).ne').val| =
        2 * Real.cosh (L.val 2 / 2)
      simpa only [pantsCenter, pantsThird, pantsOuter, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.trace_neg, abs_neg] using hT2

end WP.V5.Local.BorderedSource
