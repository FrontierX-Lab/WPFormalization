import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapJointBorel
import Papers.WP.Proof.Local.BorderedSource.OneCuffCoreWeightedCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeNumericTest
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeRetainedRadius

/-! The physical Q.7 cap weight descends to the Borel embedded group.
Its values forget the cusp marking and the coordinate frame of the cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.ActualCutFibres
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private theorem fixed_cap_majorant_eq_of_marked_image
    (N : ClassicalBorderedWPSource W M) (k : ℕ) (hs : Stable 0 (k+1))
    (L L' : ℝ) (hL : 0 < L) (hL' : 0 < L') (d : ℝ)
    (ρ : MarkedRepresentation (W.typeData 0 (k+1) hs).referencePeripheral
      (carrierBoundaryLengths k (fun _ : Fin 1 => L)))
    (τ : MarkedRepresentation (W.typeData 0 (k+1) hs).referencePeripheral
      (carrierBoundaryLengths k (fun _ : Fin 1 => L')))
    (h : markedImage ρ = markedImage τ) :
    nativeFixedCapAttachmentMajorant M k hs L hL d
        (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L) (fun _ => hL) ρ) =
      nativeFixedCapAttachmentMajorant M k hs L' hL' d
        (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L') (fun _ => hL') τ) := by
  let Y := nativeAt N.slices M 0 k 1 hs (fun _ => L) (fun _ => hL) ρ
  let Z := nativeAt N.slices M 0 k 1 hs (fun _ => L') (fun _ => hL') τ
  let C := N.native.core 0 k 1 hs (fun _ => L) (fun _ => hL) ρ
  let E : CoreCoordinateRealization Z.model.surface (markedImage ρ) :=
    h.symm ▸ N.native.core 0 k 1 hs (fun _ => L') (fun _ => hL') τ
  have hOne : Y.model.boundaries = 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr Y.boundaryIndex).symm
  unfold nativeFixedCapAttachmentMajorant
  apply Finset.sum_congr rfl
  intro a _
  exact one_cuff_weighted_cut_eq_of_shared_core C E Y.boundary hOne (Y.boundaryIndex 0)
    Z.boundary (Z.boundaryIndex 0) d (2 * Real.pi * (((k-a : ℕ) : ℝ) - 1))
    (fun t => ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight k (k-a) t))

private theorem positiveCapLengthFace_read (k : ℕ)
    (U : LengthFace (k+1) (oneWaistFace k)) :
    ∃ (L : ℝ) (hL : 0 < L), U = oneWaistLengthFace k ⟨fun _ => L,fun _ => hL⟩ := by
  let L := U.val (Fin.last k)
  have hLast : Fin.last k ∉ oneWaistFace k := by
    rintro ⟨j,hj⟩
    have he := congrArg Fin.val hj
    simp only [Fin.val_castAdd,Fin.val_last] at he
    exact (Nat.ne_of_lt j.isLt) he
  have hL : 0 < L := (U.property (Fin.last k)).2 hLast
  refine ⟨L,hL,Subtype.ext (funext ?_)⟩
  refine Fin.addCases ?_ ?_
  · intro j
    change U.val (Fin.castAdd 1 j) = _
    rw [(U.property (Fin.castAdd 1 j)).1 (mem_range_self j)]
    exact (Fin.append_left (fun _ : Fin k => (0 : ℝ)) _ _).symm
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change L = Fin.append (fun _ : Fin k => (0 : ℝ)) (fun _ : Fin 1 => L) (Fin.natAdd k 0)
    simp only [Fin.append_right]

theorem exists_original_fixed_cap_attachment_intrinsic_borel
    (N : ClassicalBorderedWPSource W M) (hCap : ClosedPlanarBoundaryCapping)
    (k : ℕ) (hs : Stable 0 (k+1)) (d : ℝ) :
    let ref := (W.typeData 0 (k+1) hs).referencePeripheral
    ∃ f : SurfaceGroup → ℝ≥0∞,
      Measurable f ∧
      (∀ (Γ : SurfaceGroup) (q : PSL2), f (WP.V5.Local.TupleIntegral.reframedSurface Γ q) = f Γ) ∧
      ∀ (L : ℝ) (hL : 0 < L)
        (ρ : MarkedRepresentation ref (carrierBoundaryLengths k (fun _ : Fin 1 => L))),
        f (markedImage ρ) = nativeFixedCapAttachmentMajorant M k hs L hL d
          (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L) (fun _ => hL) ρ) := by
  let T := W.typeData 0 (k+1) hs
  let ref := T.referencePeripheral
  obtain ⟨f,hf,hValue⟩ := exists_original_fixed_cap_attachment_majorant_total_borel N hCap k hs d
  obtain ⟨m,b,hb⟩ := exists_actual_fricke_reference_generators T
  refine ⟨frickeGroupTest ref (oneWaistFace k) f,measurable_frickeGroupTest ref _ f b hb hf,
    frickeGroupTest_reframed ref _ f,?_⟩
  intro L hL ρ
  let V := oneWaistLengthFace k ⟨fun _ => L,fun _ => hL⟩
  let t : TotalRepresentation ref (oneWaistFace k) := ⟨⟨V,ρ.val⟩,ρ.property⟩
  have hT : totalImageState ref t = (markedImage ρ).val := rfl
  have hRead : f (Quot.mk _ t) = nativeFixedCapAttachmentMajorant M k hs L hL d
      (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L) (fun _ => hL) ρ) := hValue L hL ρ
  rw [frickeGroupTest_eq_of_same_group ref _ f t (markedImage ρ) hT, hRead]
  rintro ⟨⟨U,val⟩,hval⟩ hGroup
  obtain ⟨L',hL',rfl⟩ := positiveCapLengthFace_read k U
  let η : MarkedRepresentation ref (carrierBoundaryLengths k (fun _ : Fin 1 => L')) :=
    ⟨val,hval⟩
  have hEta : markedImage η = markedImage ρ := Subtype.ext hGroup
  exact (hValue L' hL' η).trans
    ((fixed_cap_majorant_eq_of_marked_image N k hs L' L hL' hL d η ρ hEta).trans hRead.symm)

end WP.V5.Stage1.PruningAttachment
