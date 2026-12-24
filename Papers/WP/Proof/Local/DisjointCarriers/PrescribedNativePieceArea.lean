import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCutChambers
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea

/-! The same actual raw cut component has the area and inherited lift
of its prescribed marked child. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibre
open WP.V5.Spectral.QuotientConjugacyProof GraphSeam
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem canonicalArea_eq_of_group_domain_eq
    (A B : Subgroup SL(2,ℝ)) [DiscreteTopology A] [DiscreteTopology B]
    [IsCancelSMul A ℍ] [IsCancelSMul B ℍ] (hGroup : A = B)
    (C D : Set ℍ) (hDomain : C = D) :
    canonicalArea A C univ = canonicalArea B D univ := by
  subst B
  subst D
  rfl

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)

local notation "K" => WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut.orderedCut l.group
  (prescribedNativeTuple Γ l cut)

/-- The exact physical cut core and the prescribed original child share
their hyperbolic area. Its coherent child lift is inherited from the
same cut of the same original parent. -/
theorem original_prescribed_raw_piece_area_and_lift
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (i : Fin D.components) (c : Vertex Γ cut)
    (hRegion : componentRegion Γ cut c = placedInterior (ρ := ρ) q i)
    {z : ℍ} (hz : z ∈ componentRegion Γ cut c) :
    canonicalArea
      (WP.Geometry.HyperbolicModel.FiniteCut.pieceGroup l.group K z)
      (WP.Geometry.HyperbolicModel.FiniteCut.pieceDomain l.group K z) univ =
      convexCoreArea (markedImage (ρ i)) ∧
    Nonempty (SL2Lift (Deck (markedImage (ρ i)))) := by
  let U := markedImage (ρ i)
  let V := cutSurface Γ l K z
  have hMap : (Deck U).map (MulAut.conj (q i)).toMonoidHom = Deck V :=
    ((prescribedNativeTuple_cutSurface_group Γ l cut c hz).trans
      (F.original_component_group_eq_placed q Γ cut hDeck hPaths i c hRegion)).symm
  have hDomain : WP.Geometry.HyperbolicModel.FiniteCut.pieceDomain l.group K z = coreDomain (Deck V) := by
    calc
      _ = closure (placedInterior (ρ := ρ) q i) :=
        congrArg closure ((prescribedNativeTuple_chamber_eq Γ l cut c hz).trans hRegion)
      _ = (Homeomorph.smul (q i)) '' coreDomain (Deck U) := placedInterior_closure q i
      _ = _ := (conjugate_coreDomain U V (q i) hMap).symm
  have hArea : convexCoreArea U = convexCoreArea V := by
    have hm := conjugatePoint_measurePreserving U V (q i) hMap
      (quotientGeometrySpecification U) (quotientGeometrySpecification V)
    have hPre : conjugatePoint U V (q i) hMap ⁻¹' convexCoreRegion V = convexCoreRegion U :=
      Set.ext fun p => (conjugate_mem_coreRegion U V (q i) hMap p).symm
    have h := hm.measure_preimage (measurableSet_convexCoreRegion V).nullMeasurableSet
    rwa [hPre] at h
  let lc := cutLift Γ l K z
  let : DiscreteTopology (Deck V) := V.property.1
  let : IsCancelSMul (Deck V) ℍ := native_free_of_torsionFree (Deck V) V.property.2
  let : DiscreteTopology lc.group := lift_discrete (Deck V) lc
  let : IsCancelSMul lc.group ℍ := lift_free (Deck V) lc
  have hCanon := canonicalArea_eq_of_group_domain_eq lc.group
    (WP.Geometry.HyperbolicModel.FiniteCut.pieceGroup l.group K z)
    (cutLift_group Γ l K z) (coreDomain (Deck V))
    (WP.Geometry.HyperbolicModel.FiniteCut.pieceDomain l.group K z) hDomain.symm
  refine ⟨hCanon.symm.trans ((original_convexCoreArea_eq_lift_canonicalArea V lc).symm.trans
    hArea.symm),?_⟩
  exact nonempty_conjugate_lift (Deck V) (Deck U) (q i)⁻¹
    (conjugate_map_inverse U V (q i) hMap) lc

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
