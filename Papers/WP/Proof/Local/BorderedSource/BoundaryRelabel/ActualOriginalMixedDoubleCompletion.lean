import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Surface
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Local.CoreSL.NativeCore
import Papers.WP.Proof.Local.WeilPetersson.FrickeCoreCalibrationTargets
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeRegularity

/-! The physical even double gives an actual cofinite parent of the
same mixed marked convex core, with its complete original boundary cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreSL WP.V5.Local.NativeCoreDeck
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
open WP.V5.SignedWPPointGap
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.CompactCoreBoundary WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut MarkedCut
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof

private def actualCompleteMatrixQuotientLift (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (hΔ : OrbitSurface.area Δ univ ≠ ⊤) :
    SL2Lift (sourceDeck (ActualSurface.quotientSurface Δ hΔ)) where
  group := Δ
  equivalence := (deckEquiv Δ).trans (sourceDeckEquiv (ActualSurface.quotientSurface Δ hΔ)).symm
  projects a := by
    apply pslToIsometryHom_injective
    apply IsometryEquiv.ext
    intro z
    change (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) • z =
      (((sourceDeckEquiv (ActualSurface.quotientSurface Δ hΔ)).symm (deckEquiv Δ a) :
        sourceDeck (ActualSurface.quotientSurface Δ hΔ)) : PSL2) • z
    rw [← sourceDeckEquiv_action, MulEquiv.apply_symm_apply, deckEquiv_apply]
    rfl

set_option maxHeartbeats 1800000 in
-- Elaborate the same physical quotient through its native and projective deck types.
/-- The original marked image is the principal chamber of its own actual
even double, using exactly the geodesic seam classes. This works on every
nonnegative boundary face, with no preselected WP or pants stock. -/
theorem actual_original_mixed_has_exact_cofinite_double_chamber
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (m p : ℕ) (κ : Fin m → Classes.Primitive l.group)
        (_ : Injective κ)
        (_ : ∀ i, InjOn
          (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
          (Ico 0 (Classes.length l.group (κ i))))
        (_ : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
        (_ : OrbitSurface.area l.group univ ≠ ⊤)
        (_ : Fin p ≃ ParabolicCuspClass l.group)
        (z : ℍ) (_ : z ∈ cutOpen l.group (orderedCut l.group κ)),
        Deck (WP.V5.ActualCutFibre.cutSurface Γ.val l (orderedCut l.group κ) z) =
          Deck (BorderedWP.markedImage ρ) := by
  classical
  let G := BorderedWP.markedImage ρ
  let m := surfaceLift G
  let : DiscreteTopology m.group := lift_discrete (Deck G) m
  let : IsCancelSMul (Deck G) ℍ := native_free_of_torsionFree (Deck G) G.property.2
  let : IsCancelSMul m.group ℍ := lift_free (Deck G) m
  let C := CoreCover.coreDomain (Deck G)
  have hFG := markedImage_fg_of_reference P L ρ
    (finite_area_finitelyGenerated R.val R.property.2)
  have hNC := markedImage_noncyclic_of_reference P L ρ
    (deck_not_isCyclic_of_finite_area R.val R.property.2)
  let hGeo := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck G) m hFG hNC
  let hI := FGCore.core_invariant (Deck G) m
  let hC := CoreCover.coreDomain_closed (Deck G)
  let hK := CoreCover.coreDomain_convex (Deck G)
  let hWall := hGeo.2.1
  let o := hGeo.1.choose
  let hO := hGeo.1.choose_spec
  let hB := CompactCoreBoundary.core_boundary_compact (Deck G) m hFG hNC
  let hf := hGeo.2.2.1
  let E := wallEvenSL m.group C o hO
  let : DiscreteTopology E := wallEvenSL_discrete m.group C hI hC hK hWall o hO
  let : IsCancelSMul E ℍ := wallEvenSL_free m.group C hI hC hK hWall o hO
  let hED := CoreCatalogue.even_finite_area m.group C hI hC hK hWall o hO hf
  let T := ActualSurface.quotientSurface E hED
  let hReg := CollarLifted.actual_sourceDeck_regularity T
  let l : SL2Lift (sourceDeck T) := actualCompleteMatrixQuotientLift E hED
  let : DiscreteTopology l.group := by
    change DiscreteTopology E
    infer_instance
  let : IsCancelSMul l.group ℍ := by
    change IsCancelSMul E ℍ
    infer_instance
  let Γ : CofiniteSurfaceGroup := ⟨sourceGroup T hReg,source_cofinite T rfl hReg l⟩
  let F := seamClasses m.group C hI hC hK hWall o hO hB
  let f : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let κ (i : Fin (Fintype.card F)) : Classes.Primitive E := (f i).val
  have hκ : Injective κ := fun _ _ h => f.injective (Subtype.ext h)
  have hF : orderedCut E κ = F := by
    ext c
    constructor
    · rintro hc
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact (f i).property
    · intro hc
      obtain ⟨i,hi⟩ := f.surjective ⟨c,hc⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  let hS := seamClasses_simple m.group C hI hC hK hWall o hO hB
  let hD := seamClasses_disjoint m.group C hI hC hK hWall o hO hB
  have hCut : o ∈ cutOpen E F :=
    interior_subset_cutOpen m.group C hI hC hK hWall o hO hB hO
  let : Finite (ParabolicCuspClass E) := finite_parabolicCuspClass E hED
  let : Fintype (ParabolicCuspClass E) := Fintype.ofFinite _
  let p := Fintype.card (ParabolicCuspClass E)
  let β : Fin p ≃ ParabolicCuspClass E := (Fintype.equivFin _).symm
  have hDeckF : Deck (WP.V5.ActualCutFibre.cutSurface Γ.val l F o) = Deck G := by
    have hSource := actual_sourceDeck Γ.val l F o hED hS hD hCut
    change sourceDeck (CoreDoubleSeam.cutSurface m.group C hI hC hK hWall o hO hB hf) =
      Deck (WP.V5.ActualCutFibre.cutSurface Γ.val l F o) at hSource
    rw [CoreDoubleSeam.cutSurface_eq] at hSource
    rw [← hSource]
    exact sourceDeck_eq_of_lift _ (Deck G) m rfl
  refine ⟨Γ,l,inferInstance,inferInstance,Fintype.card F,p,κ,hκ,?_,?_,hED,β,o,?_,?_⟩
  · exact fun i => hS (κ i) (f i).property
  · exact fun i j hij => hD (κ i) (f i).property (κ j) (f j).property (hκ.ne hij)
  · change o ∈ cutOpen E (orderedCut E κ)
    rwa [hF]
  · change Deck (WP.V5.ActualCutFibre.cutSurface Γ.val l (orderedCut E κ) o) = Deck G
    rwa [hF]

end WP.V5.BoundaryRelabelProposal
