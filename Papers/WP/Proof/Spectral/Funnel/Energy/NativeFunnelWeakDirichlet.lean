import Papers.WP.Proof.Spectral.Funnel.Energy.ActualFunnelDirichletSpectrum
import Papers.WP.Proof.Spectral.Funnel.NativeFrontier.NativeTwoCuspFrontier
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsSourcePoint

/-! Use the actual cuff of the literal two-parabolic model for the
homogeneous exterior form, at every physical waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace WP.V5.Spectral.FunnelModes

open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeCoreFrontierProof WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.DenseCuspZero WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- Recover the single physical cuff, oriented outward, and its embedded
period cell from the same literal two-parabolic quotient. -/
private theorem literal_funnel_outward_geometry (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let _ : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
    let _ : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
    let C := CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group
    Invariant Γ C ∧ LocallyGeodesicBoundary C ∧
    ∃ (o : ℍ), o ∈ interior C ∧ ∃ (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|),
      range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C ∧
      ((conjugator γ hγ)⁻¹ • o).re < 0 ∧
      OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
        OrbitSurface.projection Γ '' frontier C ∧
      InjOn (OrbitSurface.projection Γ)
        ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1)) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let _ : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
  let _ : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let l := literalWaistLift s
  let : IsCancelSMul Λ.val.group ℍ :=
    parabolicSurfaceGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let hInv := WP.V5.Spectral.NativeCorePI1Proof.lift_core_invariant Λ l
  have hGeom := WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry Λ.val.group l
    (sourceParabolicAtWaist_fg s.val s.property) (sourceParabolicAtWaist_noncyclic s.val s.property)
  obtain ⟨o,ho⟩ := hGeom.1
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx (i : Fin 1) : 0 < x i := s.property
  let X := WP.V5.Spectral.PantsDiracProof.pantsPoint (D.typeSource 0 3 hs)
    (carrierBoundaryLengths 2 x) (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨c,_,hTrace⟩ := native_two_cusp_full_frontier D M N hs x hx X
  let b := Classes.representative Γ c
  let δ := (deckEquiv Γ).symm b.deck
  have hDeck : b.deck = deckEquiv Γ δ := ((deckEquiv Γ).apply_symm_apply b.deck).symm
  have hδ := representedAxis_hyperbolic Γ b δ hDeck
  have hProj : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator δ hδ)) =
      Classes.trace Γ c := (representedAxis_projected_trace_eq Γ b δ hδ hDeck).symm
  have hAxisδ : range (conjugateAxis (conjugator δ hδ)) ⊆ frontier C := by
    rw [← preimage_frontier Γ C hInv]
    intro z hz
    exact (hProj.trans hTrace) ▸ mem_image_of_mem _ hz
  obtain ⟨γ,hγ,hOrientation,hSame,hOut⟩ := exists_outward_cuff_orientation Γ C o ho δ hδ hAxisδ
  have hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C := hSame.symm ▸ hAxisδ
  have hPrimδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ := by
    intro a m hm ha
    apply b.primitive (deckEquiv Γ a) m hm
    rw [← map_pow, ha, ← hDeck]
  have hPrimγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ := by
    rcases hOrientation with he | he
    · exact he.symm ▸ hPrimδ
    · exact he.symm ▸ WP.Geometry.HyperbolicCusps.primitive_inverse δ hPrimδ
  have hInj := exterior_fermi_periodCell_injective Γ C (CoreCover.coreDomain_closed _)
    (CoreCover.coreDomain_convex _) hGeom.2.1 hInv o ho γ hγ hPrimγ hAxis hOut
  have hBoundary : OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)) =
      OrbitSurface.projection Γ '' frontier C := by
    rw [hSame]
    refine (hProj.trans hTrace).trans ?_
    rw [← preimage_frontier Γ C hInv]
    exact (Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)).symm
  exact ⟨hInv,hGeom.2.1,o,ho,γ,hγ,hAxis,hOut,hBoundary,hInj⟩

/-- The actual closed weak Dirichlet form of the literal model exterior,
using the physical primitive boundary and the original quotient area. -/
theorem literal_funnel_coreDirichletBottom_lower (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let _ : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
    let _ : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
    (1/4:ℝ≥0∞) ≤ coreDirichletBottom (Γ := Γ)
      (imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group))ᶜ := by
  dsimp only
  let Γ := actualFunnelGroup s
  let _ : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
  let _ : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let Λ := sourceParabolicAtWaist s.val s.property
  obtain ⟨hInv,hgeo,o,ho,γ,hγ,hAxis,hOut,hBoundary,hInj⟩ :=
    literal_funnel_outward_geometry D M N hs s
  exact actual_funnel_coreDirichletBottom_lower Γ (CoreCover.coreDomain Λ.val.group)
    (CoreCover.coreDomain_closed _) (CoreCover.coreDomain_convex _) hgeo hInv
    o ho γ hγ hAxis hOut hBoundary hInj

/-- The whole real spectrum of the genuine homogeneous Dirichlet Laplacian
of the original outward two-parabolic funnel begins at or above one quarter. -/
theorem literal_funnel_dirichlet_spectrum_lower (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (hs : WP.Stable 0 3) (s : Waist) :
    let Γ := actualFunnelGroup s
    let _ : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
    let _ : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
    let E := (imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group))ᶜ
    ∃ (hInjective : Function.Injective (coreFormProjection E))
      (hDense : DenseRange (coreFormProjection E)),
      let Δ := originalCoreDirichletLaplacianAtProjection E hInjective hDense
      ∃ b : ℝ, 1/4 ≤ b ∧ IsLeast (PartialSpectral.realSpectrum Δ) b := by
  dsimp only
  let Γ := actualFunnelGroup s
  let _ : DiscreteTopology Γ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s.val s.property)
  let _ : IsCancelSMul Γ ℍ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s.val s.property)
  let Λ := sourceParabolicAtWaist s.val s.property
  obtain ⟨hInv,hgeo,o,ho,γ,hγ,hAxis,hOut,hBoundary,hInj⟩ :=
    literal_funnel_outward_geometry D M N hs s
  exact actual_funnel_dirichlet_spectrum_lower Γ (CoreCover.coreDomain Λ.val.group)
    (CoreCover.coreDomain_closed _) (CoreCover.coreDomain_convex _) hgeo hInv
    o ho γ hγ hAxis hOut hBoundary hInj

end WP.V5.Spectral.FunnelModes
