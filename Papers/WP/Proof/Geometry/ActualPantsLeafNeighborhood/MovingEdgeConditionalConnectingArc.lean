import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExactArcComplexity
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeTwoFixedEnds
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConnectingOrbit

/-! The actual short connecting arc yields the positive-boundary
conditional cut with its two prescribed old end labels. -/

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

open WP.Critical WP.V5.Critical.DisjointPants
open WP.V5.Stage1.MovingEdgeBoundaryCost

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance conditionalConnectingDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance conditionalConnectingFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "Q" => CutComponentRealization.piece (Cuts.cut o X κ hκ)


/-- The actual original connecting arc cuts one new curve and places
both specified old waists on the same degree-one planar component of
the original bordered complement. -/
theorem moving_edge_actual_connecting_arc_two_fixed_ends
    (RG : MulticurveRestrictionGeometry G H T) (hg : 2 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) =
      (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model)
    (i j : Fin k) (hij : i ≠ j) (a : ℝ → ℍ) (ℓ : ℝ) (hℓ : 0 < ℓ) (ha : Isometry a)
    (h₀ : (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ i)))
    (h₁ : (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (κ j)))
    (hInj : InjOn ((B).surface.project ∘ a) (Icc 0 ℓ))
    (hAvoid : ∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) :
    ∃ (p : T.Orbit g n (k+1)) (ι : Fin k ↪ Fin (k+1))
      (τ : Fin (k+1) → H.Primitive g n X) (_hτ : T.orbitMem p X τ)
      (U : (T.cut p).Gluing ι (T.cut o)) (v : Fin (T.cut p).components),
      (∀ s, τ (ι s) = κ s) ∧
      (∑ s ∈ Finset.univ.filter (· ∉ range ι),H.length (τ s)) ≤
        H.length (κ i)+H.length (κ j)+2*ℓ ∧
      U.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
      let c := U.vertexMap v
      let D := RefinedComponent.descriptor U c
      (T.cut o).genus c = g ∧ (T.cut o).boundaryCount c = n-k ∧
      ∃ (a : Fin D.components) (e : Fin 2 ↪ Fin ((T.cut o).boundaryCount c)),
        RefinedComponent.fineVertex U c a = v ∧ D.genus a = 0 ∧
        CutGraphData.degree D a = 1 ∧ CutGraphData.cuspCount D a = 2 ∧
        (∀ s, D.cuspVertex (e s) = a ∧
          ∃ σ : {p : Fin k × Fin 2 // (T.cut o).edgeVertex p = c},
            σ.val.1 = (if s = (0 : Fin 2) then i else j) ∧
            e s = (Fintype.equivFin ((T.cut o).Boundary c)) (Sum.inr σ)) ∧
        ∃ hOne : Fintype.card (RefinedComponent.Edge U c) = 1,
          ∃ q : T.Orbit ((T.cut o).genus c) ((T.cut o).boundaryCount c) 1,
            fixedPairOneEdgeOrbit T e q ∧
            let Q₁ : MulticurveCutData ((T.cut o).boundaryCount c) 1 := hOne ▸ D
            Nonempty (Q₁.Isomorphism (T.cut q)) ∧
            ∀ (L : Fin ((T.cut o).boundaryCount c) → ℝ) (x : Fin 1 → ℝ),
              (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ x i) →
              (∏ a, wpVolume G (Q₁.genus a) (Q₁.boundaryCount a) (markedLengths Q₁ L x a)) =
              ∏ a, wpVolume G ((T.cut q).genus a) ((T.cut q).boundaryCount a)
                (markedLengths (T.cut q) L x a) := by
  obtain ⟨m,p,ι,τ,hτ,U,v,b₀,b₁,hm,hRead,hLen,_,hb₀,hb₁,_,hRoot,hNew,hCap⟩ :=
    moving_edge_actual_exterior_arc_root_witness_with_complexity A T AC Cuts o X κ hκ l RG
      (by omega) leaf hleaf z hz hY i j a ℓ hℓ ha h₀ h₁ hInj hAvoid
  rw [ite_eq_right hij] at hm hLen
  have hGenus : (T.cut o).genus (U.vertexMap v) = g := by
    rw [hRoot]
    exact pantsCut_genus_root (T.cut o) leaf hleaf g (T.cut_connected o) i (T.cut_euler o)
  have hBoundary : (T.cut o).boundaryCount (U.vertexMap v) = n-k := by
    let f := pantsCutLabels (T.cut o) leaf hleaf
    let I := pantsCutStarIso (T.cut o) leaf hleaf (T.cut_connected o) i g (T.cut_euler o)
    have hLabels : 2*k ≤ n := by
      have h := Fintype.card_le_of_injective f.val f.val.injective
      simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using h
    have hCount := I.boundaryCount_eq (0 : Fin (k+1))
    change (pantsCutGraph g n k f).boundaryCount (0 : Fin (k+1)) =
      (T.cut o).boundaryCount (pantsLeafRoot (T.cut o) leaf i) at hCount
    rw [hRoot]
    exact hCount.symm.trans (pantsStar_root_boundaryCount g n k f hLabels)
  let jOld : Fin 2 ↪ Fin k :=
    ⟨fun s => if s=0 then i else j,by
      intro s t h
      fin_cases s <;> fin_cases t <;> simp [hij,hij.symm] at h ⊢⟩
  let bOld (s : Fin 2) := if s=0 then b₀ else b₁
  have hSide (s : Fin 2) : (T.cut p).edgeVertex (ι (jOld s),bOld s) = v := by
    fin_cases s
    · exact hb₀
    · exact hb₁
  obtain ⟨w,E,hw,hg0,hDegree,hEnds,hMarked⟩ :=
    moving_edge_connecting_root_two_fixed_ends (T.cut p) (T.cut o) U v
      (hGenus.symm ▸ hg) (T.cut_stable p v) hCap jOld bOld hSide hNew
  have hmPos : 0 < m := by
    by_contra! h
    have hzero : m = 0 := by omega
    subst m
    have hPos : 0 < CutGraphData.degree (RefinedComponent.descriptor U (U.vertexMap v)) w := by
      rw [hDegree]; decide
    obtain ⟨s⟩ := Fintype.card_pos_iff.mp hPos
    let t := RefinedComponent.forgottenHalfSideEquiv U (U.vertexMap v) w s
    exact t.property.1 (Finite.surjective_of_injective ι.injective t.val.1)
  have hmEq : m = 1 := by omega
  subst m
  have hCatalogue := connecting_descriptor_fixed_pair_one_edge_orbit T U (U.vertexMap v)
    (T.cut_stable p) w E hg0 hDegree hEnds (fun s => (hMarked s).1)
  exact ⟨p,ι,τ,hτ,U,v,hRead,hLen,hRoot,hGenus,hBoundary,w,E,hw,hg0,hDegree,hEnds,hMarked,
    hCatalogue⟩

end WP.V5.Stage1.LeafNeighborhood
