import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonCollapse
import Mathlib.Topology.CompactOpen

/-! The boundary-walk quotient assembles actual dart collar strips. Exact
endpoint matching is imposed only on the positive strips, while the
zero level is their literal original directed edge path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function ContinuousMap
open scoped unitInterval UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.SupportRelativeCandidate WP.Geometry.HyperbolicModel

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)
  (R : NetworkRotation N) (F : (d : NetworkDart N) → C(I × I, X))
  (hGlue : ∀ (d : NetworkDart N) (t : I), F d (1,t) = F (R.face N d) (0,t))

/-- The exact original permutation of the darts gives a continuous actual
ribbon map once the two literal strip endpoints are identified. -/
def dartRibbon : C(BoundaryWalkSpace N R × I, X) := by
  let M : NetworkDart N × (I × I) → X := fun p => F p.1 p.2
  have hM : Continuous M := continuous_prod_of_discrete_left.mpr (fun d => (F d).continuous)
  let G : C((NetworkDart N × I) × I, X) :=
    ⟨fun p => F p.1.1 (p.1.2,p.2),hM.comp (Homeomorph.prodAssoc _ _ _).continuous⟩
  have hCompat (p q : NetworkDart N × I) (he : boundaryWalkRelation N R p q) :
      G.curry p = G.curry q := by
    have ht : p.2 = 1 := he.1
    have hq : q = (R.face N p.1,0) := he.2
    apply ContinuousMap.ext
    intro t
    change F p.1 (p.2,t) = F q.1 (q.2,t)
    rw [ht,hq]
    exact hGlue p.1 t
  let H : C(BoundaryWalkSpace N R,C(I,X)) :=
    ⟨Quot.lift G.curry hCompat,continuous_quot_lift hCompat G.curry.continuous⟩
  exact H.uncurry

@[simp] theorem dartRibbon_mk (d : NetworkDart N) (s t : I) :
    dartRibbon N R F hGlue (Quot.mk (boundaryWalkRelation N R) (d,s),t) = F d (s,t) := rfl

/-- The exact original regular-neighborhood data reduce to actual ambient
strip embeddings at all positive levels, their stated endpoint gluing,
and openness of the inflated strip interiors. -/
theorem collared_neighborhood_of_dart_ribbons {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : (d : NetworkDart N) → C(I × I, OrbitSurface Γ))
    (hGlue : ∀ (d : NetworkDart N) (t : I), F d (1,t) = F (R.face N d) (0,t))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (hAway : ∀ (d : NetworkDart N) (s t : I), 0 < t.val → F d (s,t) ∉ N.support)
    (hFibres : ∀ (d e : NetworkDart N) (s t a b : I), 0 < a.val → 0 < b.val →
      F d (s,a) = F e (t,b) →
        (Quot.mk (boundaryWalkRelation N R) (d,s) = Quot.mk (boundaryWalkRelation N R) (e,t) ∧
          a = b))
    (hOpen : IsOpen (⋃ d, F d '' {p | p.2.val < 1}))
    (U : Set (OrbitSurface Γ)) (hU : ∀ d, range (F d) ⊆ U) :
    ∃ D : NeighborhoodData N, D.region ⊆ U ∧ NeighborhoodSpineCollars D := by
  let f := dartRibbon N R F hGlue
  have hF (d : NetworkDart N) (s t : I) :
      f (Quot.mk (boundaryWalkRelation N R) (d,s),t) = F d (s,t) := rfl
  have hZero (p : BoundaryWalkSpace N R) : f (p,0) = boundaryWalk N R p := by
    obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
    rw [hF]
    exact hFloor d s
  have hfAway (p : BoundaryWalkSpace N R × I) (hp : 0 < p.2.val) : f p ∉ N.support := by
    obtain ⟨p,t⟩ := p
    obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
    rw [hF]
    exact hAway d s t hp
  have hInj : InjOn f {p | 0 < p.2.val} := by
    rintro ⟨p,a⟩ hp ⟨q,b⟩ hq he
    obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
    obtain ⟨⟨e,t⟩,rfl⟩ := Quot.exists_rep q
    rw [hF,hF] at he
    obtain ⟨he₀,he₁⟩ := hFibres d e s t a b hp hq he
    exact Prod.ext he₀ he₁
  have hfOpen : IsOpen (f '' {p | p.2.val < 1}) := by
    have he : f '' {p | p.2.val < 1} = ⋃ d, F d '' {p | p.2.val < 1} := by
      ext x
      constructor
      · rintro ⟨⟨p,t⟩,hp,rfl⟩
        obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
        rw [hF]
        exact mem_iUnion.mpr ⟨d,(s,t),hp,rfl⟩
      · intro hx
        obtain ⟨d,⟨s,t⟩,hp,rfl⟩ := mem_iUnion.mp hx
        exact ⟨(Quot.mk (boundaryWalkRelation N R) (d,s),t),hp,hF d s t⟩
    exact he.symm ▸ hOpen
  let a : I := ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨D,hD,hC⟩ := collared_neighborhood_of_open_ribbon N R f hZero hfAway hInj hfOpen a
    (by norm_num [a]) (by norm_num [a])
  refine ⟨D,?_,hC⟩
  rw [hD]
  rintro _ ⟨⟨p,t⟩,_,rfl⟩
  obtain ⟨⟨d,s⟩,rfl⟩ := Quot.exists_rep p
  rw [hF]
  exact hU d (mem_range_self _)

end WP.V5.Stage1.GeodesicNeighborhood
