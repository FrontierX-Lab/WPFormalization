import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExactArcComplexity
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCompetitorPhysicalCut

/-! The genuine exterior excursion of a crossing competitor yields the
same low-complexity original marked root as the native collision case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.SourceLoops
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafGenerators
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.ExteriorArc
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

open WP.V5.Stage1.CarrierMonodromy

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance exactCrossingComplexityDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance exactCrossingComplexityFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

theorem moving_edge_crossing_competitor_actual_root_witness_with_complexity
    (RG : MulticurveRestrictionGeometry G H T) (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i : Fin k) (β : H.Primitive g n X) (hne : β ≠ κ i) (hSimple : H.simple β)
    (hCross : ((B).curves.trace (A.primitiveEquiv g n X β) ∩
      (B).curves.trace (A.primitiveEquiv g n X (κ i))).Nonempty) :
    ∃ (j : Fin k) (ℓ : ℝ), 0 < ℓ ∧ ℓ < H.length β ∧
      ∃ (m : ℕ) (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
      (τ : Fin (k+m) → H.Primitive g n X) (_hτ : T.orbitMem p X τ)
      (U : (T.cut p).Gluing ι (T.cut o)) (v : Fin (T.cut p).components) (b₀ b₁ : Fin 2),
      m ≤ (if i=j then 2 else 1) ∧ (∀ e, τ (ι e) = κ e) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
        (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
      (T.cut p).edgeVertex (ι i,b₀) = v ∧ (T.cut p).edgeVertex (ι j,b₁) = v ∧
      (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut p).edgeVertex (e,b) = v) ∧
      WP.complexity ((T.cut p).genus v) ((T.cut p).boundaryCount v) ≤ 1 := by
  obtain ⟨j,a,ℓ,hℓ,hShort,ha,hInj,h₀,h₁,_,hAvoid,_,_⟩ :=
    moving_edge_competitor_physical_short_cut_with_exterior_arc A T AC Cuts o X κ hκ l
      leaf hleaf z hz hY i β hne hSimple hCross
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hRead,hLen,_,hb₀,hb₁,hNe,hRoot,hNew,hBound⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_complexity A T AC Cuts o X κ hκ l RG hg
      leaf hleaf z hz hY i j a ℓ hℓ ha h₀ h₁ hInj hAvoid
  exact ⟨j,ℓ,hℓ,hShort,m,p,ι,τ,hτ,U,v,b₀,b₁,hCount,hRead,hLen,hb₀,hb₁,hNe,hRoot,hNew,hBound⟩

end WP.V5.Stage1.LeafNeighborhood
