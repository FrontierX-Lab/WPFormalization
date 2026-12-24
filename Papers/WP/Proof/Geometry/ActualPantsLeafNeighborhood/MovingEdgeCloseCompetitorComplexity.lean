import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCloseCompetitorWitness
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExactArcComplexity

/-! Close disjoint competitors either hit an original waist first or
reach the specific new pants. Both retain the actual low-Euler root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X

local instance closeCompetitorComplexityDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance closeCompetitorComplexityFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

include RG l in
/-- A close competitor's actual short arc gives the sharp refined
vertex in both cases. Reaching the competitor keeps its two cusp labels
and its actual incidence in the cut that includes its waist. -/
theorem moving_edge_close_disjoint_competitor_actual_root_witness_with_complexity
    (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (β : H.Primitive g n X) (U : Finset (Fin n)) (hβ : H.planarSide β = some U) (hU : U.card = 2)
    (hne : ∀ i, β ≠ κ i)
    (hDis : ∀ i, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ i)))
      ((B).curves.trace (A.primitiveEquiv g n X β)))
    (oβ : T.Orbit g n 1) (hβMem : T.orbitMem oβ X (fun _ : Fin 1 => β))
    (bLeaf : Fin 1 → Fin (T.cut oβ).components)
    (hbLeaf : ∀ i, PantsLeafData (T.cut oβ) i (bLeaf i))
    (i : Fin k) (R : ℝ)
    (hNear : ∃ x ∈ range ((Cuts.cut o X κ hκ).piece (leaf i)).point,
      ∃ y ∈ range ((Cuts.cut oβ X (fun _ : Fin 1 => β) hβMem).piece (bLeaf 0)).point, dist x y < R) :
    let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
    let j₀ : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
    ∃ (d : Fin (k+1)) (ℓ : ℝ), 0 < ℓ ∧ ℓ < R ∧
      ((∃ (j : Fin k), d = j.castSucc ∧
        ∃ (m : ℕ) (q : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m))
          (τ : Fin (k+m) → H.Primitive g n X) (_hτ : T.orbitMem q X τ)
          (Qread : (T.cut q).Gluing ι (T.cut o)) (v : Fin (T.cut q).components) (b₀ b₁ : Fin 2),
          m ≤ (if i=j then 2 else 1) ∧ (∀ e, τ (ι e) = κ e) ∧
          (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤
            (if i=j then H.length (κ i) else H.length (κ i)+H.length (κ j))+2*ℓ ∧
          (T.cut q).edgeVertex (ι i,b₀) = v ∧ (T.cut q).edgeVertex (ι j,b₁) = v ∧
          (i ≠ j → (ι i,b₀) ≠ (ι j,b₁)) ∧ Qread.vertexMap v = pantsLeafRoot (T.cut o) leaf i ∧
          (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v) ∧
          WP.complexity ((T.cut q).genus v) ((T.cut q).boundaryCount v) ≤ 1) ∨
      (d = Fin.last k ∧
        ∃ (p : T.Orbit g n (k+1)) (_hp : T.orbitMem p X ρ)
          (_Pread : (T.cut p).Gluing j₀ (T.cut o)) (pLeaf : Fin (k+1) → Fin (T.cut p).components),
          (∀ j, PantsLeafData (T.cut p) j (pLeaf j)) ∧
          (T.cut p).cuspSet {pLeaf (Fin.last k)} = U ∧
          ∃ (m : ℕ) (q : T.Orbit g n (k+1+m)) (ι : Fin (k+1) ↪ Fin (k+1+m))
            (τ : Fin (k+1+m) → H.Primitive g n X) (_hτ : T.orbitMem q X τ)
            (Qread : (T.cut q).Gluing ι (T.cut p)) (v : Fin (T.cut q).components) (b₀ b₁ : Fin 2),
            m ≤ 1 ∧ (∀ e, τ (ι e) = ρ e) ∧
            (∑ e ∈ Finset.univ.filter (· ∉ range ι),H.length (τ e)) ≤ H.length (κ i)+H.length β+2*ℓ ∧
            (T.cut q).edgeVertex (ι i.castSucc,b₀) = v ∧
            (T.cut q).edgeVertex (ι (Fin.last k),b₁) = v ∧
            Qread.vertexMap v = pantsLeafRoot (T.cut p) pLeaf i.castSucc ∧
            (∀ e ∉ range ι, ∃ b : Fin 2, (T.cut q).edgeVertex (e,b) = v) ∧
            WP.complexity ((T.cut q).genus v) ((T.cut q).boundaryCount v) ≤ 1)) := by
  let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
  have hOld (e : Fin k) : ρ e.castSucc = κ e := Fin.snoc_castSucc ..
  have hLast : ρ (Fin.last k) = β := Fin.snoc_last ..
  have hIdx : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
  obtain ⟨p,hp,Pread,pLeaf,w,hPLeaf,hCusp,hw,hYw,hCore,d,a,ℓ,hℓ,hShort,ha,hStart,hEnd,hInj,hAvoid⟩ :=
    moving_edge_close_disjoint_competitor_exterior_arc A T AC Cuts RG o X κ hκ l
      hg leaf hleaf β U hβ hU hne hDis oβ hβMem bLeaf hbLeaf i R hNear
  refine ⟨d,ℓ,hℓ,hShort,?_⟩
  revert hEnd
  refine Fin.lastCases ?_ (fun j => ?_) d
  · intro hEnd
    obtain ⟨m,q,ι,τ,hτ,Qread,v,b₀,b₁,hm,hRead,hLen,_,hb₀,hb₁,_,hRoot,hNew,hBound⟩ :=
      moving_edge_actual_exterior_arc_root_witness_with_complexity A T AC Cuts p X ρ hp l RG hg
        pLeaf hPLeaf w hw hYw i.castSucc (Fin.last k) a ℓ hℓ ha hStart hEnd hInj hAvoid
    rw [ite_eq_right hIdx] at hm hLen
    rw [hOld,hLast] at hLen
    exact Or.inr ⟨rfl,p,hp,Pread,pLeaf,hPLeaf,hCusp,m,q,ι,τ,hτ,Qread,v,b₀,b₁,hm,hRead,hLen,
      hb₀,hb₁,hRoot,hNew,hBound⟩
  · intro hEnd
    have hSource (e : Fin k) := exists_original_component_native_image A T AC o X κ hκ l
      (Cuts.cut o X κ hκ) (leaf e)
    choose z hz hY using hSource
    have hAvoid' : ∀ s ∈ Ioo 0 ℓ, ∀ e,
        (B).surface.project (a s) ∉ range ((Cuts.cut o X κ hκ).piece (leaf e)).point := by
      intro s hs e
      rw [← hCore e]
      exact hAvoid s hs e.castSucc
    simp only [Fin.snoc_castSucc] at hStart hEnd
    obtain ⟨m,q,ι,τ,hτ,Qread,v,b₀,b₁,hm,hRead,hLen,_,hb₀,hb₁,hNe,hRoot,hNew,hBound⟩ :=
      moving_edge_actual_exterior_arc_root_witness_with_complexity A T AC Cuts o X κ hκ l RG hg
        leaf hleaf z hz hY i j a ℓ hℓ ha hStart hEnd hInj hAvoid'
    exact Or.inl ⟨j,rfl,m,q,ι,τ,hτ,Qread,v,b₀,b₁,hm,hRead,hLen,hb₀,hb₁,hNe,hRoot,hNew,hBound⟩

end WP.V5.Stage1.LeafNeighborhood
