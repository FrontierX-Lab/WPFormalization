import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeCoreEndCount
import Papers.WP.Proof.Local.WeilPetersson.ActualFrickeLabelledPrimitive
import Papers.WP.Proof.Local.WeilPetersson.ActualLabelledFrickeCoreArea
import Papers.WP.Proof.Local.CoreSL.BoundaryFactory

/-! Read the entire original physical boundary system from the given
positive labels, after counting every actual cusp and funnel end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.CoreDoubleSeam
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge
open WP.V5.Spectral.ActualCuspCountProof
open FiniteCut

universe u v w

namespace WP.V5.Local.WeilPetersson

local instance (Γ : SurfaceGroup) : IsCancelSMul Γ.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2

set_option maxHeartbeats 3300000 in
-- Combine literal class transport, finite component counts, and the archived original axis model.
/-- Every positive original slot labels exactly one actual physical
boundary component of the same mixed Fricke group, with its own metric
period and original unsigned PSL deck conjugacy. -/
theorem actual_labelled_fricke_core_boundary_of_peripheral
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : FN.PeripheralSystem R.val n) (L : Fin n → ℝ)
    (ρ : BorderedWP.MarkedRepresentation P L)
    (hfg : (BorderedWP.markedImage ρ).val.group.FG)
    (hnc : ¬ IsCyclic (Deck (BorderedWP.markedImage ρ)))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    ∃ (beta : BoundarySystem (BorderedWP.markedImage ρ) (Fintype.card {i : Fin n // 0 < L i}))
      (label : {i : Fin n // 0 < L i} ≃ Fin (Fintype.card {i : Fin n // 0 < L i})),
      ∀ i : {i : Fin n // 0 < L i},
        beta.lengths (label i) = L i.val ∧
        ∃ b : Deck (BorderedWP.markedImage ρ),
          ((beta.axis (label i)).deck : PSL2) =
            (b : PSL2) * ρ.val.hom (P.generator i.val) * (b : PSL2)⁻¹ ∨
          ((beta.axis (label i)).deck : PSL2) =
            (b : PSL2) * (ρ.val.hom (P.generator i.val))⁻¹ * (b : PSL2)⁻¹ := by
  classical
  let Γ := BorderedWP.markedImage ρ
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let m := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology m.group := classicalLift_discrete (Deck R.val)
    R.val.property.2
  let : IsCancelSMul m.group ℍ := classicalLift_free (Deck R.val)
    R.val.property.2
  let C := CoreCover.coreDomain (Deck Γ)
  have hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let hI := FGCore.core_invariant (Deck Γ) l
  let hClosed := CoreCover.coreDomain_closed (Deck Γ)
  let hConv := CoreCover.coreDomain_convex (Deck Γ)
  let o := hGeo.1.choose
  let ho := hGeo.1.choose_spec
  let hBound := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc
  obtain ⟨e⟩ := exists_coherent_quotient_homeomorph_from_mixed_marking ρ m l
  have hRefArea : OrbitSurface.area m.group univ ≠ ⊤ := by
    have hm := (NativeQuotient.liftForward_measurePreserving R.val m).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    have hEqual : OrbitSurface.area m.group univ = area R.val univ := by simpa using hm
    exact hEqual.trans_ne R.property.2
  have hCount := actual_bordered_end_count_eq_cofinite_of_homeomorph l.group m.group C
    hI hClosed hConv hGeo.2.1 o ho hBound hGeo.2.2.1 hRefArea e
  let Δ := wallEvenSL l.group C o ho
  let F := seamClasses l.group C hI hClosed hConv hGeo.2.1 o ho hBound
  let : DiscreteTopology Δ := wallEvenSL_discrete l.group C hI hClosed hConv hGeo.2.1 o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free l.group C hI hClosed hConv hGeo.2.1 o ho
  obtain ⟨k,⟨beta⟩,_⟩ := exists_boundarySystem_of_cut Γ l Δ F
    (seamClasses_simple l.group C hI hClosed hConv hGeo.2.1 o ho hBound)
    (seamClasses_disjoint l.group C hI hClosed hConv hGeo.2.1 o ho hBound)
    o (interior_subset_cutOpen l.group C hI hClosed hConv hGeo.2.1 o ho hBound ho)
    (pieceGroup_eq l.group C hI hClosed hConv hGeo.2.1 o ho hBound)
    (pieceDomain_eq l.group C hI hClosed hConv hGeo.2.1 o ho hBound)
  have hΦ := pieceGroup_eq l.group C hI hClosed hConv hGeo.2.1 o ho hBound
  have hCuspFinite := finite_finiteCutCuspClasses Δ F o
    (interior_subset_cutOpen l.group C hI hClosed hConv hGeo.2.1 o ho hBound ho)
    (WP.V5.Stage1.CoreCatalogue.even_finite_area l.group C hI hClosed hConv hGeo.2.1 o ho
      hGeo.2.2.1)
  rw [hΦ] at hCuspFinite
  let : Finite (ParabolicCuspClass l.group) := hCuspFinite
  let Pos := {i : Fin n // 0 < L i}
  let Zero := {i : Fin n // L i = 0}
  let classEquiv := nativeBoundaryPrimitiveEquiv Γ l beta hGeo.2.1
  let label (i : Pos) : Fin k := classEquiv.symm (positiveFrickeBoundaryClass ρ l i)
  have hLabel : Injective label :=
    classEquiv.symm.injective.comp (positiveFrickeBoundaryClass_injective ρ l)
  have hBoundaryCard : Nat.card (ConnectedComponents (boundary l.group C)) = k :=
    (Nat.card_congr (nativeBoundaryComponentEquiv Γ l beta)).trans (Nat.card_fin k)
  have hRefCard : Nat.card (ParabolicCuspClass m.group) = n :=
    actual_cuspClass_card R.val m P
  rw [hRefCard, hBoundaryCard] at hCount
  have hLessPos : Nat.card Pos ≤ k :=
    (Nat.card_le_card_of_injective label hLabel).trans_eq (Nat.card_fin k)
  have hLessZero : Nat.card Zero ≤ Nat.card (ParabolicCuspClass l.group) :=
    Nat.card_le_card_of_injective (zeroFrickeClass ρ l) (zeroFrickeClass_injective ρ l)
  let eZero : Zero ≃ {i : Fin n // ¬ 0 < L i} :=
    Equiv.subtypeEquivProp (funext fun i => propext
      ⟨fun h => by rw [h]; exact lt_irrefl (0 : ℝ),
        fun h => le_antisymm (le_of_not_gt h) (ρ.property.nonnegative i)⟩)
  let eAll : Pos ⊕ Zero ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl Pos) eZero).trans (Equiv.sumCompl (fun i : Fin n => 0 < L i))
  have hAll : Nat.card Pos + Nat.card Zero = n := by
    rw [← Nat.card_sum, Nat.card_congr eAll, Nat.card_fin]
  have hCard : k = Fintype.card Pos := by
    rw [← Nat.card_eq_fintype_card]
    omega
  clear hCount hBoundaryCard hLessPos
  subst k
  have hBij : Bijective label :=
    (Fintype.bijective_iff_injective_and_card label).mpr
      ⟨hLabel,(Fintype.card_fin _).symm⟩
  let labelEquiv := Equiv.ofBijective label hBij
  refine ⟨beta,labelEquiv,?_⟩
  intro i
  let a := positiveFrickeNativeAxis ρ l i
  let b := axisToNative Γ l (beta.axis (labelEquiv i))
  have hClass : nativeBoundaryPrimitive Γ l beta (labelEquiv i) = positiveFrickeBoundaryClass ρ l i :=
    classEquiv.apply_symm_apply _
  have hEq : Classes.classOf l.group b = Classes.classOf l.group a := congrArg Subtype.val hClass
  refine ⟨?_,?_⟩
  · calc
      beta.lengths (labelEquiv i) =
          Classes.length l.group (nativeBoundaryPrimitive Γ l beta (labelEquiv i)).val :=
        (nativeBoundaryPrimitive_length Γ l beta (labelEquiv i)).symm
      _ = Classes.length l.group (Classes.classOf l.group a) :=
        congrArg (Classes.length l.group ∘ Subtype.val) hClass
      _ = a.period := Classes.length_classOf l.group a
      _ = L i.val := positiveFrickeNativeAxis_period ρ l i
  · let E := axisDeckEquiv Γ l
    have hA : (E a.deck : PSL2) = ρ.val.hom (P.generator i.val) :=
      positiveFrickeNativeAxis_deck ρ l i
    have hB : (E b.deck : PSL2) = (beta.axis (labelEquiv i)).deck :=
      congrArg Subtype.val (E.apply_symm_apply (beta.axis (labelEquiv i)).deck)
    obtain ⟨d,hd | hd⟩ := (Classes.class_eq_iff l.group a b).mp hEq.symm
    · refine ⟨E d,Or.inl ?_⟩
      have h := congrArg (fun b => (E b : PSL2)) hd
      simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,hA,hB] using h
    · refine ⟨E d,Or.inr ?_⟩
      have h := congrArg (fun b => (E b : PSL2)) hd
      simpa only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,hA,hB] using h


variable {Ppsi : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : Stable g n} (S : ClassicalWPTypeSource B g n hs)

set_option maxHeartbeats 3300000 in
-- Combine literal class transport, finite component counts, and the archived original axis model.
/-- Every positive original slot labels exactly one actual physical
boundary component of the same mixed Fricke group, with its own metric
period and original unsigned PSL deck conjugacy. -/
theorem actual_labelled_fricke_core_boundary (L : Fin n → ℝ)
    (ρ : BorderedWP.MarkedRepresentation S.referencePeripheral L)
    (hfg : (BorderedWP.markedImage ρ).val.group.FG)
    (hnc : ¬ IsCyclic (Deck (BorderedWP.markedImage ρ)))
    (l : SL2Lift (Deck (BorderedWP.markedImage ρ))) :
    ∃ (beta : BoundarySystem (BorderedWP.markedImage ρ) (Fintype.card {i : Fin n // 0 < L i}))
      (label : {i : Fin n // 0 < L i} ≃ Fin (Fintype.card {i : Fin n // 0 < L i})),
      ∀ i : {i : Fin n // 0 < L i},
        beta.lengths (label i) = L i.val ∧
        ∃ b : Deck (BorderedWP.markedImage ρ),
          ((beta.axis (label i)).deck : PSL2) =
            (b : PSL2) * ρ.val.hom (S.referencePeripheral.generator i.val) * (b : PSL2)⁻¹ ∨
          ((beta.axis (label i)).deck : PSL2) =
            (b : PSL2) * (ρ.val.hom (S.referencePeripheral.generator i.val))⁻¹ * (b : PSL2)⁻¹ := by
  exact actual_labelled_fricke_core_boundary_of_peripheral S.referencePeripheral L ρ hfg hnc l

end WP.V5.Local.WeilPetersson
