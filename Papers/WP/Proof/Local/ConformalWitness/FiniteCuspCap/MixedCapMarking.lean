import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FiniteCapMarkedPair
import Papers.WP.Proof.Local.ActualCutComponentFamily.Marked
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount
import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeRegularity

/-! The mixed Fricke point of a genuine finite planar waist side is obtained
from its own cofinite double and its literal cusp and boundary catalogues. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FiniteCut.IntrinsicBoundary
open WP.Geometry.HyperbolicCusps WP.Topology.StandardOrientable
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedWP WP.V5.Local.CoreSL WP.V5.CutCoreDictionary
open WP.V5.ActualCutFibre WP.V5.CutComponentFamily WP.V5.NativeCoordinates
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking

local notation "SLOrbit" => WP.Geometry.HyperbolicModel.OrbitSurface

/-- Retain the given SL matrices in the canonical complete quotient. -/
private def literalCompleteQuotientLift (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (hΔ : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤) :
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

/-- The exact zero-pattern of k labelled cusps followed by one real waist. -/
def oneWaistFace (k : ℕ) : Set (Fin (k + 1)) :=
  range (Fin.castAdd 1 : Fin k → Fin (k + 1))

private theorem append_one_waist_length_face {k : ℕ} (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i) :
    ∀ i, (i ∈ oneWaistFace k → Fin.append (fun _ : Fin k => 0) L i = 0) ∧
      (i ∉ oneWaistFace k → 0 < Fin.append (fun _ : Fin k => 0) L i) := by
  intro i
  refine ⟨?_,?_⟩
  · rintro ⟨j,rfl⟩
    exact Fin.append_left _ _ _
  · revert i
    refine Fin.addCases ?_ ?_
    · intro j hj
      exact (hj (mem_range_self j)).elim
    · intro j _
      rw [Fin.append_right]
      exact hL j

/-- Every physical boundary class of a genuine single-waist cut is a
translate of precisely that waist, with its original primitive period. -/
private theorem single_waist_boundary_class_length
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (z : ℍ)
    (hz : WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z ∉ Classes.trace Γ c)
    (hs : InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ ∘
      (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
    (q : BoundaryPrimitiveClass (pieceGroup Γ {c} z) (pieceDomain Γ {c} z)) :
    Classes.length (pieceGroup Γ {c} z) q.val = Classes.length Γ c := by
  let F : Finset (Classes.Primitive Γ) := {c}
  let J := pieceGroup Γ F z
  let C := pieceDomain Γ F z
  let hCut := singleton_waist_cutOpen Γ c z hz
  have hSimple : ∀ d ∈ F, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ ∘
        (Classes.representative Γ d).axis) (Ico 0 (Classes.length Γ d)) := by
    intro d hd
    simpa only [show d = c from Finset.mem_singleton.mp hd] using hs
  have hDis : ∀ d ∈ F, ∀ e ∈ F, d ≠ e → Disjoint (Classes.trace Γ d) (Classes.trace Γ e) := by
    intro d hd e he hne
    exact (hne ((Finset.mem_singleton.mp hd).trans (Finset.mem_singleton.mp he).symm)).elim
  let hInv := pieceDomain_invariant Γ F z
  let hC := pieceDomain_closed Γ F z
  let hGeo := pieceDomain_locallyGeodesicBoundary Γ F hSimple hDis z hCut
  let q' : BoundaryPrimitiveClass J C := q
  obtain ⟨i,hI⟩ := boundaryCutLiftComponent_surjective Γ F hSimple hDis z hCut
    (boundaryClassComponent J C hInv hC q')
  have he : liftBoundaryClass Γ F z hCut hSimple hDis i = q' :=
    (boundaryClassComponent_injective J C hInv hC hGeo)
      ((liftBoundaryClass_component Γ F z hCut hSimple hDis i).trans hI)
  change Classes.length J q'.val = _
  rw [← he]
  change Classes.length J (Classes.classOf J
    (cutLiftPrimitiveAxis Γ F hSimple hDis z hCut i.val.1.val i.val.1.property
      i.val.2 i.property)) = _
  rw [Classes.length_classOf]
  change Classes.length Γ i.val.1.val = _
  rw [show i.val.1.val = c from Finset.mem_singleton.mp i.val.1.property]

/-- An actual finite planar waist side supplies a point of the original
mixed Fricke face with its actual inherited number of cusps. The representing
group has a coherent lift equal to the literal SL side stabilizer. -/
theorem actual_finite_planar_waist_in_mixed_fricke_locus
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (z : ℍ) (hz : WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z ∉ Classes.trace Γ c)
    (hs : InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
    (hInfinite : WP.Geometry.HyperbolicModel.OrbitSurface.area Γ univ = ⊤)
    (hFin : WP.Geometry.HyperbolicModel.OrbitSurface.area Γ (connectedComponentIn (Classes.trace Γ c)ᶜ (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z)) ≠ ⊤)
    (hPlan : ∀ (Z : Set (SLOrbit Γ)), IsCompact Z →
      ∀ (D : Set Z) (g m : ℕ), Nonempty (PairModel Z D g m) → g = 0)
    {k : ℕ} (hK : Nat.card (ParabolicCuspClass (pieceGroup Γ {c} z)) = k)
    {R : WP.V5.Local.Representation.CofiniteSurfaceGroup}
    (P : PeripheralSystem R.val (k + 1)) (pants : ReferencePants R P 0) :
    ∃ (G : WP.V5.Local.Representation.SurfaceGroup)
      (lG : SL2Lift (WP.V5.Local.Representation.Deck G)) (ρ : TotalRepresentation P (oneWaistFace k)),
      lG.group = pieceGroup Γ {c} z ∧ totalImageState P ρ = G.val ∧
        ρ.val.1.val (Fin.natAdd k (0 : Fin 1)) = Classes.length Γ c ∧
        (∀ m, hasAtLeastCuspClasses G m ↔ m ≤ k) := by
  classical
  obtain ⟨Δ,dΔ,fΔ,hOut⟩ := actual_finite_planar_waist_cap_double Γ c z hz hs hInfinite hFin hPlan
  let := dΔ
  let := fΔ
  obtain ⟨S,hO,hΔ,hS,hD,hJ,hC,hGenus,_,hOne⟩ := hOut
  let B := CompleteFiniteType.completeBorderedGeometry Δ hΔ
  let hB := WP.V5.Stage1.CollarLifted.actual_sourceDeck_regularity B.surface
  let l : SL2Lift (sourceDeck B.surface) := literalCompleteQuotientLift Δ hΔ
  let G := cutSurface (sourceGroup B.surface hB) l S z
  let lG := cutLift (sourceGroup B.surface hB) l S z
  have hGroup : pieceGroup Δ S z = lG.group :=
    (cutLift_group (sourceGroup B.surface hB) l S z).symm
  have hCore : pieceDomain Δ S z = CoreCover.coreDomain G.val.group :=
    native_core_eq B rfl hB l S hS hD z hO
  have hLift : lG.group = pieceGroup Γ {c} z := hGroup.symm.trans hJ
  let : DiscreteTopology lG.group := hGroup ▸ inferInstance
  let : IsCancelSMul lG.group ℍ := hGroup ▸ inferInstance
  let : Finite (ParabolicCuspClass lG.group) :=
    hGroup ▸ finite_finiteCutCuspClasses Δ S z hO hΔ
  have hK' : Nat.card (ParabolicCuspClass lG.group) = k := by rwa [hLift]
  let beta : Fin k ≃ ParabolicCuspClass lG.group :=
    (Finite.equivFinOfCardEq hK').symm
  let Q := nativePeripheral G lG beta
  obtain ⟨b,⟨bd⟩,_⟩ := exists_boundarySystem_of_cut G lG Δ S hS hD z hO hGroup hCore
  have hb : b = 1 := by
    rw [← WP.V5.Local.CoreEndsDictionary.boundary_count_eq G lG bd,← hGroup,← hCore]
    exact hOne
  subst b
  obtain ⟨M⟩ :=
    WP.V5.Local.MarkedReference.Classical.fixed_reference_marking G lG Δ hΔ S hS hD z hO hGroup
      hCore Q bd R P pants hGenus
  have hI : (interior (CoreCover.coreDomain G.val.group)).Nonempty := by
    rw [← hCore]
    exact pieceDomain_interior_nonempty Δ S z hO
  have hA : convexCoreArea G ≠ ⊤ := by
    apply core_finite_of_coordinates (finiteCutCoreCoordinates G lG
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification G)
      Δ hΔ S hS hD z hO hGroup hCore)
  let L : LengthFace (k + 1) (oneWaistFace k) :=
    ⟨Fin.append (fun _ : Fin k => 0) bd.lengths,append_one_waist_length_face _ bd.lengths_pos⟩
  let ρ : TotalRepresentation P (oneWaistFace k) :=
    ⟨(L,M.representation),M.mixedAdmissible hI hA⟩
  refine ⟨G,lG,ρ,hLift,congrArg Subtype.val (M.markedImage_eq hI hA),?_,?_⟩
  swap
  · exact fun m => hasAtLeastCuspClasses_iff_of_peripherals G m Q
  change Fin.append (fun _ : Fin k => 0) bd.lengths (Fin.natAdd k (0 : Fin 1)) = _
  rw [Fin.append_right]
  let q := WP.V5.Local.CoreEndsDictionary.nativeBoundaryPrimitive G lG bd 0
  have hLen : Classes.length lG.group q.val = bd.lengths 0 := by
    exact Classes.length_classOf _ (WP.V5.Local.CoreEndsDictionary.axisToNative G lG (bd.axis 0))
  rw [←hLen]
  have hQ : ∀ q' : BoundaryPrimitiveClass lG.group (CoreCover.coreDomain G.val.group),
      Classes.length lG.group q'.val = Classes.length Γ c := by
    rw [←hCore, hC, hLift]
    exact single_waist_boundary_class_length Γ c z hz hs
  exact hQ q

end WP.V5.Local.ConformalWitness.FiniteCuspCap
