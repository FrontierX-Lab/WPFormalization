import Papers.WP.Proof.Spectral.Hecke.Group.ActualHeckeIndexTwo
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSpectralBottom
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorCover
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMetricTail
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.FunnelActualCuspCount
import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeTwoCuspActualCore
import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.NativeTwoCuspFrontier
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier
import Papers.WP.Proof.Geometry.ActualPantsWaistAnchor.Axis
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsSourcePoint
import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Primitives

/-! The Hecke subgroup and its physical waist in the original funnel model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.PantsGeneratingPair WP.V5.Stage1.PantsWaistAnchor WP.V5.Stage1.FermiCollar
open WP.V5.Spectral WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeCoreFrontierProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Spectral.HeckePoincareProof WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.FunnelModes
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The named product AB is the actual primitive with this whole physical
frontier trace, including the single complete geodesic waist. -/
theorem original_AB_waist_is_full_frontier
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let _ := F.discrete s
    let _ := F.free s
    let w := 2*Real.cosh (s.val/4)
    let Λ := sourceParabolicAtWaist s.val s.property
    let AB := parabolicA w*parabolicB w
    ∃ c : Classes.Primitive Γ, Classes.length Γ c = s.val ∧
      Classes.trace Γ c = OrbitSurface.projection Γ '' axisSet (QuotientGroup.mk AB : PSL2) ∧
      Classes.trace Γ c = frontier (imageDomain Γ (CoreCover.coreDomain Λ.val.group)) ∧
      ∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|),
        ((γ : SL(2,ℝ)) = AB ∨ (γ : SL(2,ℝ)) = AB⁻¹) ∧ translationLength (γ : SL(2,ℝ)) = s.val ∧
        let Cell := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)
        InjOn (OrbitSurface.projection Γ) Cell ∧
        OrbitSurface.projection Γ '' Cell = (imageDomain Γ (CoreCover.coreDomain Λ.val.group))ᶜ := by
  dsimp only
  let Γ := actualFunnelGroup s
  let _ := F.discrete s
  let _ := F.free s
  let w := 2*Real.cosh (s.val/4)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx : ∀ j, 0 < x j := fun _ => s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨ρ,_⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have hw : 2 < w := source_waist_parameter_gt_two s.val s.property
  let a : Γ := ⟨generatingWord w 1,by
    rw [show Γ = (sourceHom w).range from (sourceHom_range w).symm]
    exact (wordElement w 1).property⟩
  have ha : 2 < |Matrix.trace (a : SL(2,ℝ)).val| :=
    generating_word_hyperbolic w hw 1 le_rfl
  have hPrim (b : Γ) (m : ℕ) (hm : 2 ≤ m) : b^m ≠ a := by
    intro he
    let b' : (sourceHom w).range := ⟨b.val,by rw [sourceHom_range]; exact b.property⟩
    exact wordElement_not_proper_power w hw 1 b' m hm
      (Subtype.ext (congrArg (fun v : Γ => (v : SL(2,ℝ))) he))
  let u := primitiveAxis Γ a ha hPrim
  have hAxis : range u.axis =
      axisSet (QuotientGroup.mk (parabolicA w*parabolicB w) : PSL2) := by
    calc
      _ = range (waistAxis s.val s.property) := (actual_AB_axis_range s.val s.property).symm
      _ = _ := by
        have h := axisSet_eq_range (QuotientGroup.mk (generatingWord w 1) : PSL2)
          (waistAxis s.val s.property) (waistAxis_isometry s.val s.property) s.val s.property
          (actual_AB_axis_translates s.val s.property)
        simpa only [generatingWord,pow_one] using h.symm
  let c := Classes.classOf Γ u
  have hLen : Classes.length Γ c = s.val :=
    (Classes.length_classOf Γ u).trans (actual_AB_physical_length s.val s.property)
  have hTrace : Classes.trace Γ c = OrbitSurface.projection Γ '' axisSet (QuotientGroup.mk
      (parabolicA w*parabolicB w) : PSL2) := by
    rw [show c = Classes.classOf Γ u from rfl,Classes.trace_classOf,hAxis]
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  have hPart : Classes.trace Γ c ⊆ frontier (imageDomain Γ C) := by
    rw [hTrace]
    rintro _ ⟨z,hz,rfl⟩
    change z ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C hInv]
    exact actual_AB_core_frontier T.reference T.referencePeripheral T.pants x hx ρ hz
  obtain ⟨d,_,hFull⟩ := native_two_cusp_full_frontier D M N hs x hx X
  let : IsCancelSMul Λ.val.group ℍ := parabolicSurfaceGroup_free _ hw
  have hGeo := WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry Λ.val.group
    (literalWaistLift s) (sourceParabolicAtWaist_fg s.val s.property)
    (sourceParabolicAtWaist_noncyclic s.val s.property)
  have he := boundary_class_eq_of_full_trace Γ C hInv hGeo.2.1 d hFull ⟨c,hPart⟩
  have hWhole : Classes.trace Γ c = frontier (imageDomain Γ C) :=
    (congrArg (Classes.trace Γ) he).trans hFull
  refine ⟨c,hLen,hTrace,hWhole,?_⟩
  obtain ⟨o,ho⟩ := hGeo.1
  have hAx : range (conjugateAxis (conjugator a ha)) ⊆ frontier C := by
    rw [←show range u.axis = range (conjugateAxis (conjugator a ha)) from rfl,hAxis]
    exact actual_AB_core_frontier T.reference T.referencePeripheral T.pants x hx ρ
  obtain ⟨γ,hγ,hOrient,hSame,hSide⟩ := exists_outward_cuff_orientation Γ C o ho a ha hAx
  have hAB : (a : SL(2,ℝ)) = parabolicA w*parabolicB w := by simp [a,generatingWord]
  have hPeriod : translationLength (a : SL(2,ℝ)) = s.val := actual_AB_physical_length s.val s.property
  have hΓ : ((γ : SL(2,ℝ)) = parabolicA w*parabolicB w ∨
      (γ : SL(2,ℝ)) = (parabolicA w*parabolicB w)⁻¹) ∧
      translationLength (γ : SL(2,ℝ)) = s.val ∧
      (∀ (b : Γ) (m : ℕ), 2 ≤ m → b^m ≠ γ) := by
    rcases hOrient with rfl|rfl
    · exact ⟨Or.inl hAB,hPeriod,hPrim⟩
    · rw [Subgroup.coe_inv,translationLength_inv]
      exact ⟨Or.inr (congrArg Inv.inv hAB),hPeriod,primitive_inverse a hPrim⟩
  refine ⟨γ,hγ,hΓ.1,hΓ.2.1,?_⟩
  have hAx' : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C := hSame.symm ▸ hAx
  have hBoundary := WP.V5.Stage1.CompactCoreBoundary.projected_frontier_eq Γ C hInv
  have hProjection : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
      OrbitSurface.projection Γ '' frontier C := by
    rw [hSame,←show range u.axis = range (conjugateAxis (conjugator a ha)) from rfl,hAxis,←hTrace,hWhole,hBoundary]
  have hClosed := CoreCover.coreDomain_closed Λ.val.group
  have hConvex := CoreCover.coreDomain_convex Λ.val.group
  refine ⟨exterior_fermi_periodCell_injective Γ C hClosed hConvex hGeo.2.1 hInv o ho γ hγ hΓ.2.2 hAx' hSide,?_⟩
  apply Subset.antisymm _ (exterior_fermi_periodCell_covers_core_complement Γ C hClosed hConvex
    hGeo.2.1 hInv o ho γ hγ hAx' hSide hProjection)
  rintro _ ⟨z,⟨p,hp,rfl⟩,rfl⟩
  let e := axialFermiChart (γ : SL(2,ℝ)) hγ
  have hp' : 0 < (e (e.symm p)).1 := by rw [e.apply_symm_apply]; exact hp.1
  have hDist := exterior_fermi_radial_eq_quotient_infDist_core Γ C hClosed hConvex hInv o ho γ hγ
    hAx' hSide (e.symm p) hp'
  intro hMem
  rw [Metric.infDist_zero_of_mem hMem] at hDist
  exact hp'.ne' hDist.symm

/-- The original §16 Hecke subgroup is the same complete source with two
cusps, the named waist of length s, the physical pants core and its
spectral bottom. The index is taken in the true transformation action. -/
theorem original_hecke_funnel_identification
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let _ := F.discrete s
    let _ := F.free s
    let w := 2*Real.cosh (s.val/4)
    let Λ := sourceParabolicAtWaist s.val s.property
    let AB := parabolicA w*parabolicB w
    let x : Fin 1 → ℝ := fun _ => s.val
    let hx : ∀ i, 0 < x i := fun _ => s.property
    let _ := metricSpaceFromSpecification Λ
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift Λ
        (sourceCoherentLiftAtWaist s.val s.property))
    (twoParabolicGroup w).relIndex (heckeGroup w) = 2 ∧
      (∀ (a : twoParabolicGroup w) (m : ℕ), 0 < m → a^m=1 → a=1) ∧
      Nat.card (ParabolicCuspClass Γ) = 2 ∧
      Matrix.trace AB.val = 2-w^2 ∧
      translationLength AB = s.val ∧
      OrbitSurface.projection Γ '' axisSet (QuotientGroup.mk AB : PSL2) =
        frontier (imageDomain Γ (CoreCover.coreDomain Λ.val.group)) ∧
      (∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|),
        ((γ : SL(2,ℝ)) = AB ∨ (γ : SL(2,ℝ)) = AB⁻¹) ∧ translationLength (γ : SL(2,ℝ)) = s.val ∧
        let Cell := (axialFermiChart (γ : SL(2,ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)
        InjOn (OrbitSurface.projection Γ) Cell ∧
        OrbitSurface.projection Γ '' Cell = (imageDomain Γ (CoreCover.coreDomain Λ.val.group))ᶜ) ∧
      (∀ X : G.Moduli 0 3 (carrierBoundaryLengths 2 x),
        ∃ e : (M.realize 0 2 1 hs x hx X).model.surface.Point ≃ᵢ CorePoint Λ,
          MeasurePreserving e (M.realize 0 2 1 hs x hx X).model.surface.area (coreArea Λ)) ∧
      surfaceCriticalExponent Λ = heckeExponent w ∧
      heckeDeficit w = 1/4 - actualFunnelEnergy F s := by
  dsimp only
  let w := 2*Real.cosh (s.val/4)
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx : ∀ j, 0 < x j := fun _ => s.property
  let T := W.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨ρ,_⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  have hw : 2 < w := source_waist_parameter_gt_two s.val s.property
  obtain ⟨c,_hLen,hTrace,hWhole,hCell⟩ := original_AB_waist_is_full_frontier D M N F hs s
  refine ⟨actual_hecke_index_two w hw,actual_twoParabolic_torsionFree w hw,
    actual_funnel_cuspClass_card T.reference T.referencePeripheral T.pants x hx ρ,
    ?_,?_,hTrace.symm.trans hWhole,hCell,native_two_cusp_actual_core D M N hs x hx,
    actual_waist_surface_exponent s.val s.property,actual_funnel_deficit F s⟩
  · rw [WP.V5.Spectral.ParabolicPairProof.trace_A_partner]
    delta parabolicB
    norm_num [Matrix.trace_fin_two]
    ring
  · simpa only [generatingWord,pow_one] using actual_AB_physical_length s.val s.property

end WP.V5.Spectral.HeckeIndexTwoProof
