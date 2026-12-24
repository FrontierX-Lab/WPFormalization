import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningCenteredTwists
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningForwardCriterion
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCenteredChart

/-! Smooth physical lengths and centered twists in the opened family.
All non-root letters retain the original real lifts, and only the literal
root matrix changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.Statements WP.V5.CuspOpening

namespace WP.V5.Brownian.BC.OpeningHead

open Common VertexRoot FiniteForestGeometry FiniteForestCoding

private theorem contDiff_sl2_mul_entry {s : Shape} {A B : Coordinates s → SL(2, ℝ)}
    (hA : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => A z i j))
    (hB : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => B z i j)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun z => (A z * B z) i j) := by
  convert ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j)) using 1
  funext z
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two]

private theorem contDiff_sl2_inv_entry {s : Shape} {A : Coordinates s → SL(2, ℝ)}
    (hA : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => A z i j)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun z => (A z)⁻¹ i j) := by
  simp only [Matrix.SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j
  · exact hA 1 1
  · exact (hA 0 1).neg
  · exact (hA 1 0).neg
  · exact hA 0 0

private def openingLetterLift (d : ℝ) (s : Shape) (z : Coordinates s) :
    LeafIndex s → SL(2, ℝ)
  | .inl _ => openingMatrix d
  | .inr j => actualFiniteShapeRelativeWordSL s z (FreeGroup.of (.inr j))

private theorem opening_letter_entry (d : ℝ) (s : Shape) (i : LeafIndex s) (a b : Fin 2) :
    ContDiff ℝ 1 (fun z => openingLetterLift d s z i a b) := by
  cases i with
  | inl _ => exact contDiff_const
  | inr j => exact contDiff_actual_finite_shape_relative_word_entry s (FreeGroup.of (.inr j)) a b

/-- The physical word lift over the entire relative log coordinate space. -/
def openingWordLift (d : ℝ) (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) : SL(2, ℝ) :=
  FreeGroup.lift (openingLetterLift d s z) w

theorem opening_word_entry (d : ℝ) (s : Shape)
    (w : FreeGroup (LeafIndex s)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun z => openingWordLift d s z w i j) := by
  unfold openingWordLift
  induction w using FreeGroup.induction_on generalizing i j with
  | one => simp only [map_one]; exact contDiff_const
  | of n => simp only [FreeGroup.lift_apply_of]; exact opening_letter_entry d s n i j
  | inv_of n _ =>
    simp only [map_inv,FreeGroup.lift_apply_of]
    exact contDiff_sl2_inv_entry (opening_letter_entry d s n) i j
  | mul a b ha hb =>
    simp only [map_mul]
    exact contDiff_sl2_mul_entry ha hb i j

private theorem opening_word_leaf {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (i : LeafIndex s) (d : ℝ) (hd : 0 ≤ d) :
    (openingFoldRepresentation R d hd).hom (actualFiniteShapeWordEquiv x R (FreeGroup.of i)) =
      openingFoldGenerator R.geometry.atlas d (actualLeafIndexEquiv ⟨s, x⟩ i) := by
  let v := actualLeafIndexEquiv ⟨s, x⟩ i
  have he : openingFoldHom R.geometry.atlas 0 (FreeGroup.of v) =
      (actualFiniteShapeWordEquiv x R (FreeGroup.of i) : PSL2) := by
    rw [actual_finite_shape_word_equiv_leaf,openingFoldHom,FreeGroup.lift_apply_of,
      openingFoldGenerator_zero]
    rfl
  have h := opening_marking_on_word R.geometry.atlas R.geometry.holonomy d hd _ _ he
  rw [openingFoldHom,FreeGroup.lift_apply_of] at h
  exact h

/-- Projection gives the actual marked physical word on every strict cell. -/
theorem opening_word_projects (s : Shape) (z : Coordinates s)
    (hz : StrictAdmissible 0 s z) (R : FiniteRealization ⟨s, z⟩)
    {d : ℝ} (hd : 0 ≤ d) (w : FreeGroup (LeafIndex s)) :
    project (openingWordLift d s (bcFiniteForestLogLambdaRatios s z) w) =
      (openingFoldRepresentation R d hd).hom (actualFiniteShapeWordEquiv z R w) := by
  unfold openingWordLift
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    rw [FreeGroup.lift_apply_of,opening_word_leaf]
    rcases i with ⟨⟩ | j
    · have h : (actualLeafIndexEquiv ⟨s,z⟩ (.inl ())).val = rootVertex _ := rfl
      rw [openingFoldGenerator,ite_eq_left h]
      rfl
    · have h : (actualLeafIndexEquiv ⟨s,z⟩ (.inr j)).val ≠ rootVertex _ := by
        intro he
        have h' := (actualLeafIndexEquiv ⟨s,z⟩).injective
          (show actualLeafIndexEquiv ⟨s,z⟩ (.inr j) = actualLeafIndexEquiv ⟨s,z⟩ (.inl ())
            from Subtype.ext he)
        cases h'
      rw [openingLetterLift,openingFoldGenerator,ite_eq_right h,
        actual_finite_shape_relative_word_projects s z hz R,actual_finite_shape_word_equiv_leaf]
      rfl
  | inv_of i h => simpa only [map_inv] using congrArg Inv.inv h
  | mul a b ha hb => simpa only [map_mul] using congrArg₂ (· * ·) ha hb

/-- The opened axial word trace in the common finite relative chart. -/
def openingAbsTrace (d : ℝ) (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) : ℝ :=
  |Matrix.trace (openingWordLift d s z w).val|

/-- The physical closed-geodesic length of that opened marked word. -/
def openingWordLength (d : ℝ) (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) : ℝ :=
  2 * Real.arcosh (openingAbsTrace d s z w / 2)

theorem opening_absTrace_smooth (d : ℝ) (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) (hz : 2 < openingAbsTrace d s z w) :
    ContDiffAt ℝ 1 (fun x => openingAbsTrace d s x w) z := by
  let f (x : Coordinates s) := Matrix.trace (openingWordLift d s x w).val
  have hF : ContDiff ℝ 1 f := by
    simp only [f,Matrix.trace_fin_two]
    exact (opening_word_entry d s w 0 0).add
      (opening_word_entry d s w 1 1)
  have hNe : f z ≠ 0 := by
    intro h
    change 2 < |f z| at hz
    rw [h,abs_zero] at hz
    norm_num at hz
  exact (contDiffAt_abs hNe).comp z hF.contDiffAt

theorem opening_length_smooth (d : ℝ) (s : Shape) (z : Coordinates s)
    (w : FreeGroup (LeafIndex s)) (hz : 2 < openingAbsTrace d s z w) :
    ContDiffAt ℝ 1 (fun x => openingWordLength d s x w) z := by
  let f (x : Coordinates s) := openingAbsTrace d s x w / 2
  have hD : f z ∈ Set.Ioi (1 : ℝ) := by
    change 1 < openingAbsTrace d s z w / 2
    linarith only [hz]
  have hF : ContDiffAt ℝ 1 f z :=
    (opening_absTrace_smooth d s z w hz).div_const 2
  have hArcosh : ContDiffAt ℝ 1 (Real.arcosh ∘ f) z := (Real.contDiffAt_arcosh hD).comp z hF
  change ContDiffAt ℝ 1 (fun x => 2 * (Real.arcosh ∘ f) x) z
  exact contDiffAt_const.mul hArcosh

private theorem opening_trace_readout {s : Shape} (y : Coordinates s)
    (hy : StrictAdmissible 0 s y) (S : FiniteRealization ⟨s, y⟩) {d : ℝ} (hd : 0 ≤ d)
    (w : FreeGroup (LeafIndex s))
    (hAx : IsAxial ((openingFoldRepresentation S d hd).hom (actualFiniteShapeWordEquiv y S w))) :
    let z := bcFiniteForestLogLambdaRatios s y
    let a := (openingFoldRepresentation S d hd).hom (actualFiniteShapeWordEquiv y S w)
    2 < openingAbsTrace d s z w ∧ openingWordLength d s z w = physicalLength a ∧
      openingAbsTrace d s z w = 2 * Real.cosh (physicalLength a / 2) := by
  intro z a
  let A := openingWordLift d s z w
  have hP : project A = a := opening_word_projects s y hy S hd w
  have hAx' : IsAxial (QuotientGroup.mk A : PSL2) := by
    change IsAxial (project A)
    rw [hP]
    exact hAx
  have hA := (isAxial_mk_iff A).mp hAx'
  refine ⟨hA,?_,?_⟩
  · rw [←hP]
    change 2 * Real.arcosh (|Matrix.trace A.val| / 2) = translationLength A
    exact (translationLength_eq_arcosh A hA).symm
  · rw [←hP]
    exact abs_trace_eq_cosh_translationLength A hA

private theorem actual_finite_origin_sample_ratios_contDiffAt {s : Shape} {z : Coordinates s}
    (L : Coordinates s → ℝ) (T : Fin 4 → Coordinates s → ℝ) (r : ℝ)
    (hr : 0 < r) (hL : ContDiffAt ℝ 1 L z) (hT : ∀ i, ContDiffAt ℝ 1 (T i) z)
    (hL₀ : 0 < L z)
    (hA₀ : 0 < (actualOriginTraceCoefficientSamples (L z) r (T 1 z) (T 2 z) (T 3 z)).1)
    (hB₀ : 0 < (actualOriginTraceCoefficientSamples (L z) r (T 1 z) (T 2 z) (T 3 z)).2) :
    ContDiffAt ℝ 1 (fun x =>
      let A := actualOriginTraceCoefficientSamples (L x) r (T 1 x) (T 2 x) (T 3 x)
      Neg.neg (Real.log (A.2 / A.1) / (2 * r))) z := by
  let E (x : Coordinates s) := Real.exp (r * L x)
  let F (x : Coordinates s) := Real.exp (-(r * L x))
  let U (x : Coordinates s) := (T 3 x + T 1 x - 2 * T 2 x) / (E x + F x - 2)
  let V (x : Coordinates s) := (T 3 x - T 1 x) / (E x - F x)
  have hE : ContDiffAt ℝ 1 E z := Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hL)
  have hF : ContDiffAt ℝ 1 F z :=
    Real.contDiff_exp.contDiffAt.comp z ((contDiffAt_const.mul hL).neg)
  obtain ⟨h1,h2⟩ := actual_origin_exp_separated_samples (r * L z) (mul_pos hr hL₀)
  have hU : ContDiffAt ℝ 1 U z :=
    (((hT 3).add (hT 1)).sub (contDiffAt_const.mul (hT 2))).div
      ((hE.add hF).sub contDiffAt_const) h1
  have hV : ContDiffAt ℝ 1 V z := ((hT 3).sub (hT 1)).div (hE.sub hF) h2
  have hp : 0 < (U z + V z) / 2 := hA₀
  have hn : 0 < (U z - V z) / 2 := hB₀
  have hRatio := ((hU.sub hV).div_const 2).div ((hU.add hV).div_const 2) hp.ne'
  have hLog := (Real.contDiffAt_log.mpr (div_pos hn hp).ne').comp z hRatio
  exact (hLog.div_const (2 * r)).neg

/-- The centered FN readout in the opened finite physical ratios. -/
def openingCenteredFN (d : ℝ) {s : Shape}
    (w : Fin (pantsDimension 0 (s.numLeaves + 2)) → Fin 4 → FreeGroup (LeafIndex s))
    (r : Fin (pantsDimension 0 (s.numLeaves + 2)) → ℝ)
    (z : Coordinates s) : FNCoordinateSpace 0 (s.numLeaves + 2) :=
  (fun j => openingWordLength d s z (w j 0), fun j =>
    let L := openingWordLength d s z (w j 0)
    let T (i : Fin 4) := openingAbsTrace d s z (w j i)
    let A := actualOriginTraceCoefficientSamples L (r j) (T 1) (T 2) (T 3)
    Neg.neg (Real.log (A.2 / A.1) / (2 * r j)))

/-- A single replacement of twist origins works on a whole labelled
shape and strictly differentiates the physical marked readout at every
admissible point without changing the WP measure. -/
theorem opening_smooth_centered_readout {s : Shape} {x : Coordinates s}
    (R : FiniteRealization ⟨s, x⟩)
    (S : ∀ y : {z : Coordinates s // StrictAdmissible 0 s z}, FiniteRealization ⟨s, y.val⟩)
    {A : CofiniteSurfaceGroup} {P : PeripheralSystem A.val (s.numLeaves + 2)}
    {D : ReferencePants A P 0} (E : Deck A.val ≃* Deck (openingOldReference R).val)
    {d : ℝ} (hd : 0 ≤ d) {l : Fin (s.numLeaves + 2) → ℝ} (hl : ∀ i, 0 ≤ l i)
    (M : {z : Coordinates s // StrictAdmissible 0 s z} → BorderedWP.MarkedRepresentation P l)
    (hM : ∀ y a, (M y).val.hom a = (openingFoldRepresentation (S y) d hd).hom
        (actualFiniteCommonShapeDeckChange x y.val R (S y) (E a)))
    (C : BorderedWP.ClassicalFNCoordinates D l) :
    let I := Fin (pantsDimension 0 (s.numLeaves + 2))
    ∃ (F : BorderedWP.ClassicalFNCoordinates D l) (w : I → Fin 4 → FreeGroup (LeafIndex s))
      (r : I → ℝ), BorderedWP.markedFNMeasure F = BorderedWP.markedFNMeasure C ∧
      ∀ (y : {z : Coordinates s // StrictAdmissible 0 s z}),
        let z := bcFiniteForestLogLambdaRatios s y.val
        let f := openingCenteredFN d w r
        (F.chart (BorderedWP.toMarkedClass (M y))).val = f z ∧
        HasStrictFDerivAt f (fderiv ℝ f z) z := by
  intro I
  obtain ⟨F,r,W,hMeasure,hr,hAx,hChart⟩ := opening_mixed_fn_coordinates hl C
  let G := actualFiniteShapeWordEquiv x R
  let w (j : I) (i : Fin 4) := G.symm (E (W j i))
  refine ⟨F,w,r,hMeasure,?_⟩
  intro y z f
  let ρ := M y
  let l (j : I) := physicalLength (ρ.val.hom (W j 0))
  let T (j : I) (i : Fin 4) := 2 * Real.cosh (physicalLength (ρ.val.hom (W j i)) / 2)
  let A (j : I) := actualOriginTraceCoefficientSamples (l j) (r j) (T j 1) (T j 2) (T j 3)
  have hData (j : I) (i : Fin 4) :
      2 < openingAbsTrace d s z (w j i) ∧
      openingWordLength d s z (w j i) = physicalLength (ρ.val.hom (W j i)) ∧
      openingAbsTrace d s z (w j i) = T j i := by
    have h := opening_trace_readout y.val y.property (S y) hd (w j i)
    change IsAxial ((openingFoldRepresentation (S y) d hd).hom
      (actualFiniteShapeWordEquiv y.val (S y) (w j i))) → _ at h
    have he : (openingFoldRepresentation (S y) d hd).hom
        (actualFiniteShapeWordEquiv y.val (S y) (w j i)) = ρ.val.hom (W j i) := (hM y _).symm
    dsimp only at h
    rw [he] at h
    exact h (hAx ρ j i)
  have hLength (j) : openingWordLength d s z (w j 0) = l j := (hData j 0).2.1
  have hTrace (j) (i) : openingAbsTrace d s z (w j i) = T j i := (hData j i).2.2
  have hA (j) : actualOriginTraceCoefficientSamples
      (openingWordLength d s z (w j 0)) (r j)
      (openingAbsTrace d s z (w j 1))
      (openingAbsTrace d s z (w j 2))
      (openingAbsTrace d s z (w j 3)) = A j := by
    rw [hLength,hTrace,hTrace,hTrace]
  have hChart' := hChart ρ
  have hPos : ∀ j, 0 < l j ∧ 0 < (A j).1 ∧ 0 < (A j).2 := hChart'.1
  constructor
  · change (F.chart (BorderedWP.toMarkedClass ρ)).val = f z
    rw [hChart'.2]
    apply Prod.ext
    · funext j
      change l j = openingWordLength d s z (w j 0)
      exact (hLength j).symm
    · funext j
      change -(Real.log ((A j).2 / (A j).1) / (2 * r j)) = _
      dsimp only [f,openingCenteredFN]
      rw [hA j]
  · have hDiff : ContDiffAt ℝ 1 f z := by
      dsimp only [f,openingCenteredFN]
      have hL (j) := opening_length_smooth d s z (w j 0) (hData j 0).1
      apply ContDiffAt.prodMk (contDiffAt_pi.mpr hL)
      apply contDiffAt_pi.mpr
      intro j
      exact actual_finite_origin_sample_ratios_contDiffAt
        (fun p => openingWordLength d s p (w j 0))
        (fun i p => openingAbsTrace d s p (w j i)) (r j) (hr j) (hL j)
        (fun i => opening_absTrace_smooth d s z (w j i) (hData j i).1)
        ((hLength j).symm ▸ (hPos j).1)
        ((hA j).symm ▸ (hPos j).2.1)
        ((hA j).symm ▸ (hPos j).2.2)
    exact hDiff.hasStrictFDerivAt (by norm_num)

end WP.V5.Brownian.BC.OpeningHead
