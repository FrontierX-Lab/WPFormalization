import Papers.WP.Proof.Geometry.OriginalMarkedCut.Profiles
import Papers.WP.Proof.Critical.ActualRecording.SourcePantsTopology
import Papers.WP.Proof.Critical.CutGraphData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.OriginalMarkedCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

local notation "D" => cutData B hc l κ hi hs hd β
local notation "P" a:max => pieceAt B hc l κ hi hs hd β a
local notation "F" => FiniteCut.MarkedCut.orderedCut l.group κ
local notation "v" a:max => Equiv.symm (FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β) a

theorem pieceAt_cusps (a : Fin (D).components) :
    (P a).model.cusps=WP.Critical.CutGraphData.cuspCount D a := by
  simpa only [Fintype.card_fin,WP.Critical.CutGraphData.cuspCount] using
    Fintype.card_congr (cuspEquiv B hc l κ hi hs hd β a)

theorem pieceAt_boundaries (a : Fin (D).components) :
    (P a).model.boundaries=WP.Critical.CutGraphData.degree D a := by
  simpa only [Fintype.card_fin,WP.Critical.CutGraphData.degree] using
    Fintype.card_congr (halfSideEquiv B hc l κ hi hs hd β a)

/-- TRUE type labels of this genuine original-source factory imply the
whole boundary-aware exception topology; not arbitrary old weak R tags. -/
theorem true_two_cusp_pants (a : Fin (D).components)
    (hg : (D).genus a=0) (hn : WP.Critical.CutGraphData.cuspCount D a=2)
    (hb : WP.Critical.CutGraphData.degree D a=1) : WP.External.PantsCluster.HasPantsTopology (P a).model := by
  have hcu : (P a).model.cusps=2 := (pieceAt_cusps B hc l κ hi hs hd β a).trans hn
  have hbd : (P a).model.boundaries=1 := (pieceAt_boundaries B hc l κ hi hs hd β a).trans hb
  exact NonPantsTypes.source_finitecut_hasPantsTopology B hc l F
    (FiniteCut.GlobalFactory.lift l.group F (v a)) (FiniteCut.GlobalFactory.lift_mem l.group F (v a))
    (FiniteCut.MarkedCut.orderedCut_simple l.group κ hs)
    (FiniteCut.MarkedCut.orderedCut_disjoint l.group κ hd) hg hcu hbd

theorem nonpants_excludes_true_type (a : Fin (D).components)
    (hnot : ¬WP.External.PantsCluster.HasPantsTopology (P a).model) :
    ¬((D).genus a=0 ∧ WP.Critical.CutGraphData.cuspCount D a=2 ∧ WP.Critical.CutGraphData.degree D a=1) := by
  rintro ⟨h0,h2,h1⟩
  exact hnot (true_two_cusp_pants B hc l κ hi hs hd β a h0 h2 h1)

theorem pieceAt_negativeEuler (a : Fin (D).components) :
    (P a).model.negativeEuler=WP.complexity ((D).genus a) ((D).boundaryCount a) := by
  have he := (P a).model.euler_eq
  rw [pieceAt_genus B hc l κ hi hs hd β a,pieceAt_cusps B hc l κ hi hs hd β a,
    pieceAt_boundaries B hc l κ hi hs hd β a] at he
  rw [WP.Critical.CutGraphData.boundaryCount_eq]
  unfold WP.complexity
  omega

end WP.V5.Stage1.OriginalMarkedCut
