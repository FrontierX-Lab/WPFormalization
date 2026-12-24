import Papers.WP.Proof.External.PantsFigureEight
import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.FigureEight
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy
import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLClasses
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.NativePantsTopology

/-! Transfer the actual primitive two-cusp word to the original bordered
moduli surface and then to the common cluster family by its existing
physical pants isometry. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

open scoped UpperHalfPlane MatrixGroups

universe u v w

namespace WP.Critical.PantsCluster

open WP.External WP.External.PantsCluster WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Stage1.PantsGeneratingPair
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- The primitive class comes from the actual normalized subgroup through
the complete native class equivalence. The waist uses the actual indexed
boundary class of the original moduli point. -/
theorem native_two_cusp_figureEight (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (x : Fin 1 → ℝ) (hx : ∀ i, 0 < x i)
    (X : G.Moduli 0 3 (carrierBoundaryLengths 2 x)) :
    let S := M.realize 0 2 1 hs x hx X
    ∃ a : S.model.curves.Primitive, a ≠ S.boundary.curve (S.boundaryIndex 0) ∧
      S.model.curves.length a = 2 * Real.arcosh (2 + Real.cosh (x 0 / 2)) := by
  obtain ⟨rho, rfl⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  let S := nativeAt D M 0 2 1 hs x hx rho
  let CS := N.core 0 2 1 hs x hx rho
  let t := x 0
  let q := 2 * Real.cosh (t / 4)
  have hq : 2 < q := source_waist_parameter_gt_two t (hx 0)
  obtain ⟨C, hC, _⟩ := marked_two_cusp_conjugacy _ _ (W0.typeData 0 3 hs).pants x hx rho
  let L := sourceCoherentLiftAtWaist t (hx 0)
  let _ : IsCancelSMul L.group ℍ := sourceSLGroup_free q hq
  let e := nativePrimitiveSLEquiv S.model.curves CS C hC L
  let a := e.symm (figureEightClass q hq)
  have ha : S.model.curves.length a = 2 * Real.arcosh (2 + Real.cosh (t / 2)) := by
    calc
      _ = Classes.length L.group (e a) := (nativePrimitiveSLEquiv_length _ CS C hC L a).symm
      _ = Classes.length (sourceHom q).range (figureEightClass q hq) :=
        congrArg (Classes.length L.group) (e.apply_symm_apply _)
      _ = Axial.translationLength (figureEightMatrix q) := figureEightClass_translationLength q hq
      _ = _ := figureEight_actual_length t (hx 0)
  refine ⟨a, ?_, ha⟩
  intro he
  change a = S.boundary.curve (S.boundaryIndex 0) at he
  rw [he, S.length_eq 0] at ha
  have hcos := Real.cosh_pos (t / 2)
  have hgt := (Real.arcosh_lt_arcosh hcos (by positivity : 0 < 2 + Real.cosh (t / 2))).mpr
    (by linarith : Real.cosh (t / 2) < 2 + Real.cosh (t / 2))
  rw [Real.arcosh_cosh (by linarith [hx 0] : 0 ≤ t / 2)] at hgt
  change t = _ at ha
  linarith

/-- At each requested waist, the same native pants has the primitive
figure-eight. The existing uniqueness isometry supplies its class in the
cluster family, including its distinction from that family's waist. -/
theorem figureEightClassics_of_native_pants (F : Family.{u,w}) (U : UniquenessClassics F)
    (D : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource D M) (hs : WP.Stable 0 3) : FigureEightClassics F := by
  intro s
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx (i : Fin 1) : 0 < x i := s.property
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs)
    (carrierBoundaryLengths 2 x) (carrier_lengths_nonnegative 2 x hx)
  let S := M.realize 0 2 1 hs x hx X
  let j := S.boundaryIndex 0
  have hsLength : S.model.curves.length (S.boundary.curve j) = s.val := S.length_eq 0
  have hboundary : S.model.boundaries = 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr S.boundaryIndex).symm
  have hp := NativePantsTopologyProof.native_two_cusp_hasPantsTopology D M N hs x hx X
  obtain ⟨a, ha, hlen⟩ := native_two_cusp_figureEight D M N hs x hx X
  change a ≠ S.boundary.curve j at ha
  change S.model.curves.length a = 2 * Real.arcosh (2 + Real.cosh (s.val / 2)) at hlen
  let s' : Waist := ⟨S.model.curves.length (S.boundary.curve j),
    (S.model.curves.representative (S.boundary.curve j)).period_pos⟩
  have heq : s' = s := Subtype.ext hsLength
  have hIso : ∃ e : PantsIsometry S.model (F.model s'),
      e.primitive (S.boundary.curve j) = (F.boundary s').curve (F.waist s') :=
    U.isometry S.model hp S.boundary hboundary j
  rw [heq] at hIso
  obtain ⟨e, he⟩ := hIso
  let a' := (F.marking s).symm (e.primitive a)
  have ha' : F.marking s a' = e.primitive a := (F.marking s).apply_symm_apply _
  refine ⟨a', ?_, ?_⟩
  · intro hh
    apply ha
    apply e.primitive.injective
    rw [he, ← ha', hh]
    exact F.marking_waist s
  · rw [Family.length, ha', e.length]
    exact hlen

end WP.Critical.PantsCluster
