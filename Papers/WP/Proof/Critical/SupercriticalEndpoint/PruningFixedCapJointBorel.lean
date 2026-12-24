import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentOriginal
import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitTotal
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickeLengthFibre

/-! A single Borel weight on the entire original positive-cuff cap
family, identifying its values with the physical Q.7 majorant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Stage1.CoherentLift WP.V5.Spectral
open WP.V5.Spectral.PlanarCutoffs WP.Geometry.HyperbolicModel.CompleteFiniteType

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private theorem originalFixedCapBoundaryLengths_on_face (k : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ i,
      (i ∈ oneWaistFace k → carrierBoundaryLengths k (fun _ : Fin 1 => L) i = 0) ∧
      (i ∉ oneWaistFace k → 0 < carrierBoundaryLengths k (fun _ : Fin 1 => L) i) :=
  (oneWaistLengthFace k ⟨fun _ => L,fun _ => hL⟩).property

theorem exists_original_fixed_cap_attachment_majorant_total_borel
    (N : ClassicalBorderedWPSource W M) (hCap : ClosedPlanarBoundaryCapping)
    (k : ℕ) (hs : Stable 0 (k+1)) (d : ℝ) :
    let ref := (W.typeData 0 (k+1) hs).referencePeripheral
    ∃ f : TotalModuli ref (oneWaistFace k) → ℝ≥0∞,
      Measurable f ∧
      ∀ (L : ℝ) (hL : 0 < L)
        (ρ : MarkedRepresentation ref (carrierBoundaryLengths k (fun _ : Fin 1 => L))),
        let face : LengthFace (k+1) (oneWaistFace k) :=
          ⟨carrierBoundaryLengths k (fun _ => L),originalFixedCapBoundaryLengths_on_face k L hL⟩
        f (moduliSlice ref face (toModuli ρ)) =
          nativeFixedCapAttachmentMajorant M k hs L hL d
            (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L) (fun _ => hL) ρ) := by
  dsimp only
  let S := W.typeData 0 (k+1) hs
  let R := S.reference
  let l₀ := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l₀.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l₀.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let hf := S.reference_lift_area_ne_top l₀
  let hg := S.reference_lift_genus l₀ hf
  let I := ↥(Finset.Icc 1 (k-2))
  let l (a : I) := k - a.val
  let J (a : I) := {K : Finset (Fin k) // K.card = l a}
  have hℓ (a : I) : 2 ≤ l a ∧ l a < k := by
    have ha := Finset.mem_Icc.mp a.property
    dsimp [l]
    omega
  let src (a : I) (K : J a) := original_fixed_cap_labelled_word_measure_test N k hs l₀ hCap hf hg
    K.val (K.property.symm ▸ (hℓ a).1) (K.property.symm ▸ (hℓ a).2)
  let word (a : I) (K : J a) := (src a K).choose
  let F (a : I) (t : ℝ) := ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight k (l a) t)
  let f (Y : TotalModuli S.referencePeripheral (oneWaistFace k)) :=
    ∑ a : I, ∑ K : J a,
      totalReferenceOrbitLengthTest S.markingGroup (word a K).deck ((Iic d).indicator (F a)) Y
  refine ⟨f,?_,?_⟩
  · unfold f
    apply Finset.measurable_sum
    intro a _
    apply Finset.measurable_sum
    intro K _
    have hF : Measurable (F a) := by
      unfold F nativeFixedCapAttachmentLengthWeight
      fun_prop
    exact measurable_totalReferenceOrbitLengthTest S.markingGroup (word a K).deck _
      (hF.indicator measurableSet_Iic)
  · intro L hL ρ
    obtain ⟨D₀,_,_⟩ := actual_reference_marked_loop_for_label_subset S.referencePeripheral l₀ hCap hf hg ∅
    let x : Fin 1 → ℝ := fun _ => L
    let hx : ∀ j, 0 < x j := fun _ => hL
    let Γ := markedImage ρ
    let l₁ := classicalLift (Deck Γ) Γ.property.2
    let Y := nativeAt N.slices M 0 k 1 hs x hx ρ
    let C := N.native.core 0 k 1 hs x hx ρ
    let face : LengthFace (k+1) (oneWaistFace k) :=
      ⟨carrierBoundaryLengths k x,originalFixedCapBoundaryLengths_on_face k L hL⟩
    change (∑ a : I, ∑ K : J a,
      totalReferenceOrbitLengthTest S.markingGroup (word a K).deck ((Iic d).indicator (F a))
        (moduliSlice S.referencePeripheral face (toModuli ρ))) =
      ∑ a ∈ Finset.Icc 1 (k-2), nativeFixedCapAreaAttachmentSlice M k hs L hL d (k-a)
        (nativeSourcePoint N.slices 0 k 1 hs x hx ρ)
    rw [←Finset.sum_coe_sort (Finset.Icc 1 (k-2))
      (fun a => nativeFixedCapAreaAttachmentSlice M k hs L hL d (k-a)
        (nativeSourcePoint N.slices 0 k 1 hs x hx ρ))]
    apply Finset.sum_congr rfl
    intro a _
    let native (K : Finset (Fin k)) : ℝ≥0∞ :=
      ∑ γ ∈ Y.model.curves.short d,
        if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
          FixedCapAxisSplit hx ρ (C.markedAxisEquiv.symm (Y.model.curves.representative γ)) K
        then F a (Y.model.curves.length γ) else 0
    have hB : Y.model.boundaries = 1 := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr Y.boundaryIndex).symm
    calc
      _ = ∑ K : J a, native K.val := by
        apply Finset.sum_congr rfl
        intro K _
        calc
          _ = referenceOrbitLengthTest S.markingGroup (word a K).deck ((Iic d).indicator (F a))
                (toModuli ρ) :=
              totalReferenceOrbitLengthTest_moduliSlice S.markingGroup (word a K).deck
                face ((Iic d).indicator (F a)) (toModuli ρ)
          _ = _ := by
            have hCutoff : (Iic d).indicator (F a) = (fun t => if t ≤ d then F a t else 0) := by
              funext t
              simp only [Set.indicator_apply,Set.mem_Iic]
            rw [hCutoff]
            exact ((src a K).choose_spec.2 x hx d).2 ρ (F a)
      _ = ∑ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (l a), native K :=
        fixed_cap_allocation_sum_eq_powersetCard k (l a) native
      _ = _ := (actual_fixed_cap_area_cutoff_eq_labelled_sums S l₀ D₀ x hx ρ l₁ C
        Y.boundary hB (Y.boundaryIndex 0) (l a) d (F a)).symm

end WP.V5.Stage1.PruningAttachment
