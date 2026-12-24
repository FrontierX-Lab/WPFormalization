import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallGroupFactors
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.CoreEndsDictionary.PeripheralLift

/-! Joint Borel readout of the exact modified old coefficient from the actual
discrete PSL group and the old lift. No measurable choice of coherent SL
subgroup, primitive element or cusp chart is needed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.Local.FN WP.V5.Local.AxisIntersection
open WP.V5.Local.DeckPathBorel WP.V5.Local.SamplingCounting
open WP.V5.Local.CoreEndsDictionary WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1 WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.GlobalCollarFactor WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection

local instance actualLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance actualLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private theorem measurable_of_visible_decks {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (P : Set (A × PSL2))
    (hP : MeasurableSet P) (v : A × PSL2 → ℝ) (hv : Measurable v) (f : A → ℝ)
    (hValue : ∀ a g, g ∈ (G a).val.group → (a,g) ∈ P → f a = v (a,g))
    (hWitness : ∀ a, f a ≠ 1 → ∃ g, g ∈ (G a).val.group ∧ (a,g) ∈ P) :
    Measurable f := by
  intro s hs
  let V : Set A := {a | ∃ g : PSL2, g ∈ (G a).val.group ∧ (a,g) ∈ P}
  let U : Set A :=
    {a | ∃ g : PSL2, g ∈ (G a).val.group ∧ (a,g) ∈ P ∩ v ⁻¹' s}
  have hV : MeasurableSet V := measurableSet_exists_deck G hG P hP
  have hU : MeasurableSet U := measurableSet_exists_deck G hG _ (hP.inter (hv hs))
  have he : f ⁻¹' s = U ∪ (Vᶜ ∩ (fun _ : A => (1 : ℝ)) ⁻¹' s) := by
    ext a
    change f a ∈ s ↔ a ∈ U ∨ a ∉ V ∧ (1 : ℝ) ∈ s
    by_cases h : a ∈ V
    · obtain ⟨g,hg,hP⟩ := h
      rw [or_iff_left (fun h' => h'.1 ⟨g,hg,hP⟩)]
      constructor
      · intro hf
        refine ⟨g,hg,hP,?_⟩
        change v (a,g) ∈ s
        rwa [← hValue a g hg hP]
      · rintro ⟨b,hb,hbP,hs⟩
        rw [hValue a b hb hbP]
        exact hs
    · have hf : f a = 1 := by
        by_contra hn
        exact h (hWitness a hn)
      have hu : a ∉ U := fun ⟨g,hg,hP,_⟩ => h ⟨g,hg,hP⟩
      simp only [hf,hu,false_or,h,not_false_eq_true,true_and]
  rw [he]
  exact hU.union (hV.compl.inter (measurable_const hs))

private theorem primitiveIn_iff_lift (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : l.group) :
    IsPrimitiveIn Γ.val.group (l.equivalence a : PSL2) ↔
    a ≠ 1 ∧ ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b^m ≠ a := by
  rw [← primitive_lift_iff Γ l a]
  constructor
  · rintro ⟨_,hn,hp⟩
    exact ⟨fun he => hn (congrArg Subtype.val he),
      fun b m hm he => hp b.val b.property m hm (congrArg Subtype.val he)⟩
  · rintro ⟨hn,hp⟩
    exact ⟨(l.equivalence a).property,fun he => hn (Subtype.ext he),
      fun b hb m hm he => hp ⟨b,hb⟩ m hm (Subtype.ext he)⟩

private theorem pslWaistLength_coherent (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : l.group) (ha : 2 < |Matrix.trace (a : SL(2,ℝ)).val|) :
    pslWaistLength (l.equivalence a : PSL2) = translationLength (a : SL(2,ℝ)) := by
  apply pslWaistLength_eq_period _ (hyperbolicAxis (a : SL(2,ℝ)) ha)
    (isometry_hyperbolicAxis _ ha) _ (translationLength_pos _ ha)
  intro t
  rw [CoherentLift.lift_action]
  exact hyperbolicAxis_translates _ ha t

private theorem measurable_heightRatio : Measurable heightRatio := by
  have htrans : Measurable transition := transition_smooth.continuous.measurable
  unfold heightRatio CuspDisk.density logDensity
  fun_prop

private theorem measurable_visibleCircumference :
    Measurable (fun x : ℝ × ℝ => visibleCircumference x.1 x.2) := by
  unfold visibleCircumference
  fun_prop

private theorem measurable_inflatedRatio :
    Measurable (fun f : ℝ => (inflatedDensity collarB f / f)^2) := by
  have hProfile : Measurable CollarInflation.profile := profile_smooth.continuous.measurable
  unfold inflatedDensity
  fun_prop

section Families

variable {A : Type*} [MeasurableSpace A] (G : A → SurfaceGroup) (hG : Measurable G)
  (l : ∀ a, SL2Lift (Deck (G a))) (z : A → ℍ) (hz : Measurable z)

private def deckDisplacement (q : A × PSL2) : ℝ := dist (z q.1) (q.2 • z q.1)

include hz in
private theorem measurable_deckDisplacement : Measurable (deckDisplacement z) := by
  unfold deckDisplacement
  exact (hz.comp measurable_fst).dist (measurable_snd.smul (hz.comp measurable_fst))

include hG hz

/-- Joint Borel readout of the actual cap multiplier on the old part. -/
theorem measurable_groupCapFactor_family :
    Measurable (fun a => groupCapFactor (l a).group (OrbitSurface.projection (l a).group (z a))) := by
  let P : Set (A × PSL2) := {p | (G p.1,p.2) ∈
    {q : SurfaceGroup × PSL2 | IsPrimitiveIn q.1.val.group q.2 ∧ IsParabolicPSL q.2} ∧
    deckDisplacement z p ≤ 2 * normInnerCut}
  have hD := measurable_deckDisplacement z hz
  have hP : MeasurableSet P :=
    (measurableSet_primitiveParabolic.preimage ((hG.comp measurable_fst).prodMk measurable_snd)).inter
      (measurableSet_le hD measurable_const)
  let v (p : A × PSL2) := heightRatio (uniformHeight (deckDisplacement z p / 2))
  have hu : Measurable uniformHeight := by
    unfold uniformHeight
    fun_prop
  have hv : Measurable v := measurable_heightRatio.comp (hu.comp (hD.div_const 2))
  apply measurable_of_visible_decks G hG P hP v hv
  · intro a g hg h
    let b := (l a).equivalence.symm ⟨g,hg⟩
    have hb : (l a).equivalence b = ⟨g,hg⟩ := (l a).equivalence.apply_symm_apply _
    have hb' : (l a).equivalence b = g := congrArg Subtype.val hb
    have hPrim := (primitiveIn_iff_lift (G a) (l a) b).mp (hb'.symm ▸ h.1.1)
    have hTrace := (lift_parabolic_iff (G a) (l a) b hPrim.1).mp (hb'.symm ▸ h.1.2)
    let c : primitiveParabolics (l a).group := ⟨b,hPrim.1,hTrace,hPrim.2⟩
    have hMove : g • z a = (b : SL(2,ℝ)) • z a :=
      (congrArg (fun f : PSL2 => f • z a) hb').symm.trans (CoherentLift.lift_action _ (l a) b _)
    have hCut : dist (z a) (b • z a) ≤ 2 * normInnerCut := by
      change dist (z a) ((b : SL(2,ℝ)) • z a) ≤ 2 * normInnerCut
      rw [← hMove]
      exact h.2
    rw [groupCapFactor_eq_of_visible_parabolic _ c _ hCut]
    unfold v deckDisplacement
    rw [hMove]
    rfl
  · intro a hf
    obtain ⟨c,hc⟩ := exists_visible_parabolic_of_groupCapFactor_ne_one _ (z a) hf
    let g := (l a).equivalence c.val
    refine ⟨g.val,g.property,⟨⟨?_,?_⟩,?_⟩⟩
    · exact (primitiveIn_iff_lift (G a) (l a) c.val).mpr ⟨c.property.1,c.property.2.2⟩
    · exact (lift_parabolic_iff (G a) (l a) c.val c.property.1).mpr c.property.2.1
    · change dist (z a) ((g : PSL2) • z a) ≤ _
      rw [CoherentLift.lift_action]
      exact hc

/-- Joint Borel readout of the actual inflated-collar multiplier on the old part. -/
theorem measurable_groupGlobalFactor_family :
    Measurable (fun a => groupGlobalFactor (l a).group (OrbitSurface.projection (l a).group (z a))) := by
  let c (p : A × PSL2) := visibleCircumference (pslWaistLength p.2) (deckDisplacement z p)
  have hD := measurable_deckDisplacement z hz
  have hL : Measurable (fun p : A × PSL2 => pslWaistLength p.2) :=
    measurable_pslWaistLength.comp measurable_snd
  have hC : Measurable c := measurable_visibleCircumference.comp (hL.prodMk hD)
  let P : Set (A × PSL2) := {p | IsPrimitiveIn (G p.1).val.group p.2 ∧ IsAxial p.2 ∧
    pslWaistLength p.2 ≤ collarDelta ∧ c p ≤ 6 * collarB}
  have hP : MeasurableSet P :=
    (measurableSet_primitiveRelation.preimage ((hG.comp measurable_fst).prodMk measurable_snd)).inter
      ((measurableSet_isAxial.preimage measurable_snd).inter
        ((measurableSet_le hL measurable_const).inter (measurableSet_le hC measurable_const)))
  let v (p : A × PSL2) := (inflatedDensity collarB (c p) / c p)^2
  have hv : Measurable v := measurable_inflatedRatio.comp hC
  apply measurable_of_visible_decks G hG P hP v hv
  · intro a g hg h
    let b := (l a).equivalence.symm ⟨g,hg⟩
    have hb : (l a).equivalence b = ⟨g,hg⟩ := (l a).equivalence.apply_symm_apply _
    have hb' : (l a).equivalence b = g := congrArg Subtype.val hb
    have hPrim := (primitiveIn_iff_lift (G a) (l a) b).mp (hb'.symm ▸ h.1)
    have hA : 2 < |Matrix.trace (b : SL(2,ℝ)).val| := by
      apply (isAxial_mk_iff (b : SL(2,ℝ))).mp
      rw [(l a).projects b,hb']
      exact h.2.1
    have hMove : g • z a = (b : SL(2,ℝ)) • z a :=
      (congrArg (fun f : PSL2 => f • z a) hb').symm.trans (CoherentLift.lift_action _ (l a) b _)
    have hLen : pslWaistLength g = translationLength (b : SL(2,ℝ)) := by
      rw [← hb']
      exact pslWaistLength_coherent (G a) (l a) b hA
    have hShort : translationLength (b : SL(2,ℝ)) ≤ collarDelta := hLen ▸ h.2.2.1
    have hc : c (a,g) = visibleCircumference (translationLength (b : SL(2,ℝ)))
        (dist (z a) ((b : SL(2,ℝ)) • z a)) := by
      change visibleCircumference (pslWaistLength g) (dist (z a) (g • z a)) = _
      rw [hLen,hMove]
    change _ = (inflatedDensity collarB (c (a,g)) / c (a,g))^2
    rw [hc]
    exact groupGlobalFactor_eq_of_visible_primitive _ b hA hPrim.2 hShort _
      (hc ▸ h.2.2.2)
  · intro a hf
    obtain ⟨b,hA,hPrim,hShort,hBuf,_⟩ :=
      exists_visible_primitive_of_groupGlobalFactor_ne_one _ (z a) hf
    let g := (l a).equivalence b
    have hAx : IsAxial (g : PSL2) := by
      rw [show (g : PSL2) = QuotientGroup.mk (b : SL(2,ℝ)) from ((l a).projects b).symm]
      exact (isAxial_mk_iff _).mpr hA
    have hb : b ≠ 1 := by
      intro he
      have hNe := axial_ne_one hAx
      exact hNe (by rw [show g = 1 by simp [g,he]]; rfl)
    have hLen := pslWaistLength_coherent (G a) (l a) b hA
    refine ⟨g.val,g.property,?_,hAx,hLen.symm ▸ hShort,?_⟩
    · exact (primitiveIn_iff_lift (G a) (l a) b).mpr ⟨hb,hPrim⟩
    · change visibleCircumference (pslWaistLength (g : PSL2))
        (dist (z a) ((g : PSL2) • z a)) ≤ 6 * collarB
      rw [hLen,CoherentLift.lift_action]
      exact hBuf

/-- The literal old conformal-area multiplier of the original cusp filling
and short-collar inflation is joint Borel in the actual group and point,
independently of the selected coherent lift. -/
theorem measurable_groupModifiedOldFactor_family :
    Measurable (fun a => groupModifiedOldFactor (l a).group
      (OrbitSurface.projection (l a).group (z a))) :=
  (measurable_groupCapFactor_family G hG l z hz).mul
    (measurable_groupGlobalFactor_family G hG l z hz)

end Families
end WP.V5.Spectral.ActualFilledNormal
