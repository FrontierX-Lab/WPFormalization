import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSelectedCofiniteCurves
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualZeroFrickeRootedPrimitiveLengthLaw
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthGeometryIdentification
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot
import Papers.WP.Proof.Local.AreaRootedClasses.Law

/-! The original selected cofinite quotient supplies the primitive length
process and measured pointed quotient on the same normalized WP sample. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry
open WP.V5.Local.BorderedWP
  (actualZeroSliceIdentification actualPrimitiveLengthMeasure actualPrimitiveDeckLengthMeasure
    measurable_actualPrimitiveLengthMeasure actualPrimitiveDeckLengthMeasure_eq_geometry
    actual_zeroFrickeRootLaw_toModuli)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1.NativeQuotient

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}

private def zeroMarkedRepresentative (ρ : FN.MarkedRepresentation P) :
    BorderedWP.MarkedRepresentation P (fun _ => 0) :=
  ⟨ρ.val,((actualZeroSliceIdentification P).admissible_iff ρ.val).mpr ρ.property⟩

private theorem actual_zero_slice_selected_cofinite_moduli (ρ : FN.MarkedRepresentation P) :
    (actualZeroSliceIdentification P).moduli.symm (FN.toUnmarkedClass ρ) =
      BorderedWP.toModuli (zeroMarkedRepresentative ρ) := by
  apply (actualZeroSliceIdentification P).moduli.injective
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- Read the exact original zero-slice primitive process on the cofinite
WP quotient. -/
def actualCofinitePrimitiveLengthMeasure (x : UnmarkedClass P) : Measure ℝ :=
  actualPrimitiveLengthMeasure P (fun _ => 0) ((actualZeroSliceIdentification P).moduli.symm x)

theorem measurable_actual_cofinite_primitive_length_measure :
    Measurable (actualCofinitePrimitiveLengthMeasure (P := P)) :=
  (measurable_actualPrimitiveLengthMeasure P (fun _ => 0)).comp
    (actualZeroSliceIdentification P).moduli.symm.continuous.measurable

/-- The same selected native geometry has exactly the primitive periods of
the original zero-slice point process, including their full multiplicities. -/
theorem actual_cofinite_primitive_length_measure_eq_source
    (ρ : FN.MarkedRepresentation P) (C : LabelledCuspGeometry (FN.markedImage ρ) n) :
    let B := actualCofiniteQuotientSource (cofiniteMarkedImage ρ) C
    actualCofinitePrimitiveLengthMeasure (FN.toUnmarkedClass ρ) =
      Measure.sum (fun c : B.curves.Primitive => Measure.dirac (B.curves.length c)) := by
  let Γ := cofiniteMarkedImage ρ
  let B := actualCofiniteQuotientSource Γ C
  let h := actualCofiniteQuotientSource_regularity Γ C
  have hGroup : (Deck Γ.val).map (MulAut.conj (1 : PSL2)).toMonoidHom =
      Deck (sourceGroup B.surface h) := by
    have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
      ext a
      simp
    rw [actualCofiniteQuotientSource_group Γ C h,hId,Subgroup.map_id]
  have hRead : actualCofinitePrimitiveLengthMeasure (FN.toUnmarkedClass ρ) =
      actualPrimitiveDeckLengthMeasure Γ.val := by
    unfold actualCofinitePrimitiveLengthMeasure
    rw [actual_zero_slice_selected_cofinite_moduli]
    rfl
  exact hRead.trans (actualPrimitiveDeckLengthMeasure_eq_geometry Γ.val B.surface B.curves rfl h
    (pslToIsometryHom (1 : PSL2)) (actual_isometric_deck_conjugacy_of_psl Γ.val _ 1 hGroup))

/-- The exact physical area-and-angle probability of the selected quotient
equals the existing Fricke root law at the same original cofinite point. -/
theorem actual_cofinite_surface_frame_law_eq_zero_slice (ρ : FN.MarkedRepresentation P) :
    surfaceFrameLaw (cofiniteMarkedImage ρ) = zeroFrickeRootLaw P (actualZeroSliceIdentification P)
      ((actualZeroSliceIdentification P).moduli.symm (FN.toUnmarkedClass ρ)) := by
  rw [actual_zero_slice_selected_cofinite_moduli,actual_zeroFrickeRootLaw_toModuli]
  rfl

private def actualCofiniteFrameKernel (s : UnmarkedClass P → FN.MarkedRepresentation P)
    (hs : Measurable s) : Kernel (UnmarkedClass P) SurfaceGroup where
  toFun x := surfaceFrameLaw (cofiniteMarkedImage (s x))
  measurable' := by
    have h := (measurable_actual_marked_image_state P).comp hs
    exact measurable_surfaceFrameLaw.comp h.subtype_mk.subtype_mk

private instance (s : UnmarkedClass P → FN.MarkedRepresentation P) (hs : Measurable s) :
    IsMarkovKernel (actualCofiniteFrameKernel s hs) := by
  constructor
  intro x
  change IsProbabilityMeasure (surfaceFrameLaw (cofiniteMarkedImage (s x)))
  infer_instance

/-- The joint law of the exact primitive process and whole rooted measured
geometry associated to one WP probability on its original cofinite quotient. -/
def actualCofiniteRootedCurveLaw (s : UnmarkedClass P → FN.MarkedRepresentation P)
    (hs : Measurable s) (μ : Measure (UnmarkedClass P)) : Measure (Measure ℝ × ProperGHP) :=
  (μ.compProd (actualCofiniteFrameKernel s hs)).map
    (fun p => (actualCofinitePrimitiveLengthMeasure p.1,
      quotientClass quotientClassicalGeometry p.2))

/-- Both marginals use the exact same WP point. The measured pointed
quotient has its original, unscaled physical area. -/
theorem actual_cofinite_rooted_curve_law_probability
    (s : UnmarkedClass P → FN.MarkedRepresentation P) (hs : Measurable s)
    (μ : Measure (UnmarkedClass P)) [IsProbabilityMeasure μ] :
    let ν := actualCofiniteRootedCurveLaw s hs μ
    IsProbabilityMeasure ν ∧ ν.fst = μ.map actualCofinitePrimitiveLengthMeasure ∧
      ν.snd = μ.bind (fun x => surfaceGHPLaw quotientClassicalGeometry
        (cofiniteMarkedImage (s x))) := by
  let f := actualCofinitePrimitiveLengthMeasure (P := P)
  let h := quotientClass quotientClassicalGeometry
  let K := actualCofiniteFrameKernel s hs
  let F (p : UnmarkedClass P × SurfaceGroup) := (f p.1,h p.2)
  have hf : Measurable f := measurable_actual_cofinite_primitive_length_measure
  have hh : Measurable h := measurable_quotientClass quotientClassicalGeometry
  have hF : Measurable F := (hf.comp measurable_fst).prodMk (hh.comp measurable_snd)
  change IsProbabilityMeasure ((μ.compProd K).map F) ∧ ((μ.compProd K).map F).fst = _ ∧
    ((μ.compProd K).map F).snd = _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst hF]
    change (μ.compProd K).map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst,← Measure.fst,Measure.fst_compProd]
  · rw [Measure.snd,Measure.map_map measurable_snd hF]
    change (μ.compProd K).map (h ∘ Prod.snd) = _
    rw [← Measure.map_map hh measurable_snd,← Measure.snd,Measure.snd_compProd]
    apply Measure.ext
    intro V hV
    rw [Measure.map_apply hh hV,Measure.bind_apply (hV.preimage hh) K.measurable.aemeasurable]
    have hObs : Measurable (fun x => surfaceGHPLaw quotientClassicalGeometry
        (cofiniteMarkedImage (s x))) :=
      (Measure.measurable_map h hh).comp K.measurable
    rw [Measure.bind_apply hV hObs.aemeasurable]
    apply lintegral_congr
    intro x
    exact (Measure.map_apply hh hV).symm

end WP.V5.GenuineChildCut
