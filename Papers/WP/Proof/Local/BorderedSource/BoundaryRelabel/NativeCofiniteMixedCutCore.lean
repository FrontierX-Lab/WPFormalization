import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Local.CutNielsen.Classical
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Local.CoreSL.AxisToPSL

/-! The genuine finite native cut of a cofinite completion has precisely
the actual convex core of its own restricted effective deck group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.Stage1.PrimitiveTransport
open WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.WordMinimum (nativePrimitiveAxis)
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m : ℕ} (κ : Fin m → Classes.Primitive l.group)

private def originalNativePSLCut (i : Fin m) : PSLAxis Γ.val :=
  axisToPSL Γ.val l (Classes.representative l.group (κ i))

omit [DiscreteTopology l.group] in
private theorem originalNativePSLCut_recovers_tuple :
    prescribedNativeTuple Γ.val l (originalNativePSLCut Γ l κ) = κ := by
  funext i
  let a := Classes.representative l.group (κ i)
  let b := nativePrimitiveAxis Γ.val l (originalNativePSLCut Γ l κ i)
  have hDeck : b.deck = a.deck := by
    change deckEquiv l.group (l.equivalence.symm (l.equivalence ((deckEquiv l.group).symm a.deck))) = _
    rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]
  change Classes.classOf l.group b = κ i
  rw [← Classes.class_representative l.group (κ i)]
  apply (Classes.class_eq_iff l.group b a).mpr
  exact ⟨1,Or.inl (by simpa only [inv_one,one_mul,mul_one] using hDeck.symm)⟩

omit [DiscreteTopology l.group] in
private theorem originalNativePSLCut_isSimple
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j))) :
    IsSimpleCut Γ.val (originalNativePSLCut Γ l κ) := by
  let cut := originalNativePSLCut Γ l κ
  have hRec := originalNativePSLCut_recovers_tuple Γ l κ
  have hLength (i : Fin m) : Classes.length l.group (κ i) = (cut i).period := by
    rw [← congrFun hRec i]
    exact prescribedNativeTuple_length Γ.val l cut i
  have hTrace (i : Fin m) :
      liftHomeomorph Γ.val l '' Classes.trace l.group (κ i) = pslAxisTrace Γ.val (cut i) := by
    rw [← congrFun hRec i,prescribedNativeTuple_trace]
  refine ⟨?_,?_⟩
  · intro i
    rw [← hLength i]
    intro s hsS t htT he
    apply hs i hsS htT
    exact (liftHomeomorph Γ.val l).injective he
  · intro i j h
    rw [← hTrace i,← hTrace j]
    exact (hd i j h).image (liftHomeomorph Γ.val l).injective.injOn subset_union_left subset_union_right

/-- A true native cofinite cut and the physical PSL cut have the same
actual chosen open chamber and its same literal component group. -/
theorem native_cofinite_cut_surface_realizes_psl_component
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)) :
    ∃ (a : Fin m → PSLAxis Γ.val) (v : Vertex Γ.val a),
      IsSimpleCut Γ.val a ∧ prescribedNativeTuple Γ.val l a = κ ∧
      pieceDomain l.group (orderedCut l.group κ) z = closure (componentRegion Γ.val a v) ∧
      cutSurface Γ.val l (orderedCut l.group κ) z = componentSurface Γ.val a v := by
  let cut := originalNativePSLCut Γ l κ
  have hRec := originalNativePSLCut_recovers_tuple Γ l κ
  have hOpen := prescribedNativeTuple_cutOpen Γ.val l cut
  rw [hRec] at hOpen
  have hz' : z ∈ CutTree.cutOpen Γ.val cut := hOpen ▸ hz
  let v : Vertex Γ.val cut := ConnectedComponents.mk (⟨z,hz'⟩ : CutPoint Γ.val cut)
  have hZ : z ∈ componentRegion Γ.val cut v := ⟨hz',rfl⟩
  have hDeck := prescribedNativeTuple_cutSurface_group Γ.val l cut v hZ
  rw [hRec] at hDeck
  have hSurface : cutSurface Γ.val l (orderedCut l.group κ) z = componentSurface Γ.val cut v := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    ext b
    change b ∈ Deck (cutSurface Γ.val l (orderedCut l.group κ) z) ↔
      b ∈ Deck (componentSurface Γ.val cut v)
    rw [hDeck]
  have hPiece := prescribedNativeTuple_chamber_eq Γ.val l cut v hZ
  rw [hRec] at hPiece
  exact ⟨cut,v,originalNativePSLCut_isSimple Γ l κ hs hd,hRec,congrArg closure hPiece,hSurface⟩

/-- The ordinary cofinite cut theorem applies directly to the same
native matrix cut, with its original geometric core. -/
theorem native_cofinite_pieceDomain_eq_core
    (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)) :
    pieceDomain l.group (orderedCut l.group κ) z =
      CoreCover.coreDomain (Deck (cutSurface Γ.val l (orderedCut l.group κ) z)) := by
  obtain ⟨cut,v,hSimple,_,hPiece,hSurface⟩ :=
    native_cofinite_cut_surface_realizes_psl_component Γ l κ hs hd z hz
  have hQ : QuotientGeometrySpecification (componentSurface Γ.val cut v) := by
    rw [← hSurface]
    exact quotientGeometrySpecification_of_lift _ (cutLift Γ.val l (orderedCut l.group κ) z)
  have hDom := (WP.V5.Local.CutNielsen.Classical.finite_area_cut_core Γ.val cut
    hSimple v Γ.property (quotientGeometrySpecification_of_lift _ l) hQ).1
  rw [hSurface,hDom]
  exact hPiece

#print axioms native_cofinite_cut_surface_realizes_psl_component
#print axioms native_cofinite_pieceDomain_eq_core

end WP.V5.BoundaryRelabelProposal
