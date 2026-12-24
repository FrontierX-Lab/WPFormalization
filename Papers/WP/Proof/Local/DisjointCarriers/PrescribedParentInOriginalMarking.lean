import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphMarkedGeometry
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedEmptyCutMarking
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! The exact same prescribed parent is a complete marked representation
of the original WP reference, with the literal sewn peripheral labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.V5.Local.CutNielsen
open WP.V5.Stage1.CoherentLift GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {g n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

/-- The original cofinite marked reference receives the actual same
prescribed group, geodesics, cut chambers and inherited cusps. -/
theorem actual_prescribed_parent_with_full_original_marking
    (hg : Stable g n) (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (root : Fin D.components) :
    let F := actual_prescribed_graph_frames W₀ D st x ρ τ
    let U := W₀.typeData g n hg
    ∃ (q : Fin D.components → PSL2) (Γ : CofiniteSurfaceGroup)
      (cut : Fin r → PSLAxis Γ.val) (C : Fin D.components → Vertex Γ.val cut)
      (P : PeripheralSystem Γ.val n) (σ : FN.MarkedRepresentation U.referencePeripheral),
        (∀ a b, ∃ w : GraphSeam.Word (F.nativeAlgebra q) a b, w.eval = 1) ∧
        FN.markedImage σ = Γ.val ∧
        Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
        IsSimpleCut Γ.val cut ∧
        (∀ e, (cut e).period = x.val e ∧ range (cut e).axis = F.placedAxis q (e,1) ∧
          projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (cut e)) ∧
        (∀ i, componentRegion Γ.val cut (C i) = PrescribedGraphFrames.placedInterior (ρ := ρ) q i ∧
          closure (componentRegion Γ.val cut (C i)) =
            PrescribedGraphFrames.placedClosedCore (ρ := ρ) q i ∧
          Deck (componentSurface Γ.val cut (C i)) = (F.nativeAlgebra q).group i) ∧
        (∀ j, (P.generator j : PSL2) = PrescribedGraphFrames.placedCuspDeck (ρ := ρ) q j) ∧
        ∀ j : Fin n, ∃ b : Deck Γ.val,
          σ.val.hom (U.referencePeripheral.generator j) =
            (b : PSL2) * (P.generator j : PSL2) * (b : PSL2)⁻¹ ∨
          σ.val.hom (U.referencePeripheral.generator j) =
            (b : PSL2) * (P.generator j : PSL2)⁻¹ * (b : PSL2)⁻¹ := by
  intro F U
  obtain ⟨q,_hq,hPaths,Γ,cut,hDeck,hCore,_hArea,hSimple,hCut,C,P,hC,hP⟩ :=
    actual_prescribed_cofinite_parent_marked_geometry (W₀ := W₀) (ρ := ρ) (τ := τ) hAtlas hConn root
  let l := surfaceLift Γ.val
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ.val) l
  let _ : IsCancelSMul (Deck Γ.val) ℍ := native_free_of_torsionFree (Deck Γ.val) Γ.val.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ.val) l
  obtain ⟨hCusp,hArea⟩ := F.original_parent_cusp_count_and_lift_area_toReal q Γ
    hDeck hPaths hAtlas root l P hEuler
  obtain ⟨σ,hΓ,hLabels⟩ := exists_original_complete_marked_representation Γ U.reference l
    (original_lift_area_ne_top Γ l) U.referencePeripheral P U.pants hCore hCusp hArea
  exact ⟨q,Γ,cut,C,P,σ,hPaths,hΓ,hDeck,hSimple,hCut,hC,hP,hLabels⟩


/-- The original cofinite marked reference receives the actual same
prescribed group, geodesics, cut chambers and inherited cusps. -/
theorem actual_prescribed_parent_with_original_marking
    (hg : Stable g n) (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (root : Fin D.components) :
    let F := actual_prescribed_graph_frames W₀ D st x ρ τ
    let U := W₀.typeData g n hg
    ∃ (q : Fin D.components → PSL2) (Γ : CofiniteSurfaceGroup)
      (cut : Fin r → PSLAxis Γ.val) (C : Fin D.components → Vertex Γ.val cut)
      (P : PeripheralSystem Γ.val n) (σ : FN.MarkedRepresentation U.referencePeripheral),
        FN.markedImage σ = Γ.val ∧
        Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
        IsSimpleCut Γ.val cut ∧
        (∀ e, (cut e).period = x.val e ∧ range (cut e).axis = F.placedAxis q (e,1) ∧
          projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (cut e)) ∧
        (∀ i, componentRegion Γ.val cut (C i) = PrescribedGraphFrames.placedInterior (ρ := ρ) q i ∧
          closure (componentRegion Γ.val cut (C i)) =
            PrescribedGraphFrames.placedClosedCore (ρ := ρ) q i ∧
          Deck (componentSurface Γ.val cut (C i)) = (F.nativeAlgebra q).group i) ∧
        (∀ j, (P.generator j : PSL2) = PrescribedGraphFrames.placedCuspDeck (ρ := ρ) q j) ∧
        ∀ j : Fin n, ∃ b : Deck Γ.val,
          σ.val.hom (U.referencePeripheral.generator j) =
            (b : PSL2) * (P.generator j : PSL2) * (b : PSL2)⁻¹ ∨
          σ.val.hom (U.referencePeripheral.generator j) =
            (b : PSL2) * (P.generator j : PSL2)⁻¹ * (b : PSL2)⁻¹ := by
  intro F U
  obtain ⟨q,Γ,cut,C,P,σ,_hPaths,hΓ,hDeck,hSimple,hCut,hC,hP,hLabels⟩ :=
    actual_prescribed_parent_with_full_original_marking (W₀ := W₀) (ρ := ρ) (τ := τ)
      hg hAtlas hConn hEuler root
  exact ⟨q,Γ,cut,C,P,σ,hΓ,hDeck,hSimple,hCut,hC,hP,hLabels⟩

end WP.V5.Stage1.DisjointCarriers
