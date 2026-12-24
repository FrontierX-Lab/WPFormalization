import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningRecordedVertexDarts
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningAngularBoundaryWalks
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualMarkedReturningVertexOrder
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualCollaredNeighborhood

/-! A true signed return arc on a physical old cuff has precisely its
old cuff walk and the two literal corner walks in the actual collar. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.GeodesicNeighborhood WP.V5.Stage1.SupportRelativeCandidate
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial

open Classical in
/-- Retain the exact old cuff, return-arm parametrizations and three
boundary cycles for a positive-shore original returning arc. -/
theorem exists_actual_oriented_returning_boundary_cycles
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a) (L b ℓ : ℝ)
    (hb : 0 < b) (hbL : b < L) (hℓ : 0 < ℓ)
    (hPer : Periodic (OrbitSurface.projection Γ ∘ u) L)
    (hInj : InjOn (OrbitSurface.projection Γ ∘ u) (Ico 0 L))
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) = OrbitSurface.projection Γ (u 0))
    (h₁ : OrbitSurface.projection Γ (a ℓ) = OrbitSurface.projection Γ (u b))
    (hAway : ∀ r ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a r) ∉
      range (OrbitSurface.projection Γ ∘ u))
    (P₀ P₁ : SL(2, ℝ)) (s₀ s₁ : ℝ)
    (hBase₀ : a 0 = conjugateAxis P₀ s₀) (hBase₁ : a ℓ = conjugateAxis P₁ s₁)
    (hFrame₀ : ∀ r, OrbitSurface.projection Γ (conjugateAxis P₀ (s₀ + r)) =
      OrbitSurface.projection Γ (u r))
    (hFrame₁ : ∀ r, OrbitSurface.projection Γ (conjugateAxis P₁ (s₁ + r)) =
      OrbitSurface.projection Γ (u (b + r)))
    (hSide₀ : ∀ r ∈ Ioo 0 ℓ, (P₀⁻¹ • a r).re < 0)
    (hSide₁ : ∀ r ∈ Ioo 0 ℓ, (P₁⁻¹ • a (ℓ - r)).re < 0)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hSub : range (OrbitSurface.projection Γ ∘ u) ∪
      (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (E : RecordedThreeEdges N ![0, b, 0] ![b, L, ℓ]
        ![OrbitSurface.projection Γ ∘ u, OrbitSurface.projection Γ ∘ u,
          OrbitSurface.projection Γ ∘ a]),
      N.support = range (OrbitSurface.projection Γ ∘ u) ∪
        (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      ∃ e : Fin 3 ≃ D.rotation.BoundaryCycle N, ∀ i, D.rotation.cycleDarts N (e i) =
        {(E.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,false)),
         (E.index.prodCongr (Equiv.refl Bool)) (returningSameShoreBoundaryDarts (i,true))} := by
  obtain ⟨N,hGeo,hSupport,hV,hEdge,_,_,⟨E⟩⟩ :=
    moving_edge_returning_spine_with_cells Γ u a hu ha L b ℓ hb hbL hℓ
      hPer hInj hArc h₀ h₁ hAway
  let f := OrbitSurface.projection Γ ∘ u
  let g := OrbitSurface.projection Γ ∘ a
  let p := f 0
  let q := f b
  have hL : 0 < L := hb.trans hbL
  have hpq : p ≠ q := fun h => hb.ne (hInj ⟨le_rfl,hL⟩ ⟨hb.le,hbL⟩ h)
  have hPer' : Periodic f L := hPer
  have hClose : f L = p := by simpa only [p,zero_add] using hPer' 0
  obtain ⟨dP,dQ,hP,hQ⟩ := actual_returning_recorded_vertex_darts N f g b L ℓ
    E hpq hClose h₀ h₁
  obtain ⟨angle,R,C,G,ε,hε,hWidth,_,⟨hI,hR,hVertex⟩,hCut⟩ :=
    exists_actual_geodesic_neighborhood_marked_rails_with_vertex_angles Γ N hGeo
  obtain ⟨D,r,hDU,hColl,_,_,_,⟨hRot,hRead⟩⟩ := hCut U hU (hSupport ▸ hSub) 1 one_pos
  have hVert (x : OrbitSurface Γ) (d : DartAt N x) : x ∈ N.vertices := by
    rw [← d.property]
    rcases d with ⟨⟨e,k⟩,_⟩
    cases k
    · exact N.start_vertex e
    · exact N.finish_vertex e
  have hCurve (i : Fin 3) : N.curve (E.index i) = (![f,f,g] : Fin 3 → ℝ → _) i :=
    congrFun E.curve_eq i
  have hStart (i : Fin 3) : N.start (E.index i) = (![0,b,0] : Fin 3 → ℝ) i :=
    congrFun E.start_eq i
  have hFinish (i : Fin 3) : N.finish (E.index i) = (![b,L,ℓ] : Fin 3 → ℝ) i :=
    congrFun E.finish_eq i
  have hP_F : ∀ t, OrbitSurface.projection Γ (conjugateAxis P₀ (s₀+t)) =
      N.curve (dP 0).val.1 (dartTravel N (dP 0).val t) := by
    intro t
    rw [hP]
    change _ = N.curve (E.index 0) (N.start (E.index 0)+t)
    rw [hCurve,hStart]
    change _ = f (0+t)
    rw [zero_add]
    exact hFrame₀ t
  have hP_A : ∀ t, OrbitSurface.projection Γ (a t) =
      N.curve (dP 1).val.1 (dartTravel N (dP 1).val t) := by
    intro t
    rw [hP]
    change _ = N.curve (E.index 2) (N.start (E.index 2)+t)
    rw [hCurve,hStart]
    change g t = g (0+t)
    rw [zero_add]
  have hP_B : ∀ t, OrbitSurface.projection Γ (conjugateAxis P₀ (s₀-t)) =
      N.curve (dP 2).val.1 (dartTravel N (dP 2).val t) := by
    intro t
    rw [hP]
    change _ = N.curve (E.index 1) (N.finish (E.index 1)-t)
    rw [hCurve,hFinish]
    change _ = f (L-t)
    rw [show L-t = -t+L by ring,hPer',sub_eq_add_neg]
    exact hFrame₀ (-t)
  let a' (r : ℝ) := a (ℓ - r)
  have ha' : Isometry a' := ha.comp (Isometry.of_dist_eq (fun s t => by
    rw [Real.dist_eq,Real.dist_eq,show (ℓ-s)-(ℓ-t) = -(s-t) by ring,abs_neg]))
  have hQ_F : ∀ t, OrbitSurface.projection Γ (conjugateAxis P₁ (s₁+t)) =
      N.curve (dQ 0).val.1 (dartTravel N (dQ 0).val t) := by
    intro t
    rw [hQ]
    change _ = N.curve (E.index 1) (N.start (E.index 1)+t)
    rw [hCurve,hStart]
    exact hFrame₁ t
  have hQ_A : ∀ t, OrbitSurface.projection Γ (a' t) =
      N.curve (dQ 1).val.1 (dartTravel N (dQ 1).val t) := by
    intro t
    rw [hQ]
    change _ = N.curve (E.index 2) (N.finish (E.index 2)-t)
    rw [hCurve,hFinish]
    rfl
  have hQ_B : ∀ t, OrbitSurface.projection Γ (conjugateAxis P₁ (s₁-t)) =
      N.curve (dQ 2).val.1 (dartTravel N (dQ 2).val t) := by
    intro t
    rw [hQ]
    change _ = N.curve (E.index 0) (N.finish (E.index 0)-t)
    rw [hCurve,hFinish]
    change OrbitSurface.projection Γ (conjugateAxis P₁ (s₁-t)) = f (b-t)
    rw [sub_eq_add_neg s₁ t,sub_eq_add_neg b t]
    exact hFrame₁ (-t)
  have hLenP : N.finish (dP 1).val.1 - N.start (dP 1).val.1 = ℓ := by
    rw [hP]
    change N.finish (E.index 2) - N.start (E.index 2) = _
    rw [hFinish,hStart]
    exact sub_zero ℓ
  have hLenQ : N.finish (dQ 1).val.1 - N.start (dQ 1).val.1 = ℓ := by
    rw [hQ]
    change N.finish (E.index 2) - N.start (E.index 2) = _
    rw [hFinish,hStart]
    exact sub_zero ℓ
  have hOrdP := actual_marked_returning_vertex_angular_order Γ N p (angle p)
    (hVertex p (hVert p (dP 0))) dP P₀ s₀ a ha hBase₀ hP_F hP_A hP_B
    (fun t ht => hSide₀ t (hLenP ▸ ht))
  have hOrdQ := actual_marked_returning_vertex_angular_order Γ N q (angle q)
    (hVertex q (hVert q (dQ 0))) dQ P₁ s₁ a' ha'
    (by simpa only [a',sub_zero] using hBase₁) hQ_F hQ_A hQ_B
    (fun t ht => hSide₁ t (hLenQ ▸ ht))
  have hCycles := actual_returning_same_shore_boundaries_of_angular_orders N angle hI
    E.index p q dP dQ hP hQ hOrdP hOrdQ
  refine ⟨N,D,E,hSupport,hDU,hColl,hV,Nat.card_eq_fintype_card.trans hEdge,?_⟩
  rw [hRot,hR]
  exact hCycles

end WP.V5.Stage1.LeafNeighborhood
