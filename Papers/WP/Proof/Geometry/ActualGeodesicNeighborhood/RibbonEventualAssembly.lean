import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonLocalAssembly

/-! For a finite original ribbon, endpoint gluing at all sufficiently
small positive levels suffices. Restricting the common radius preserves
the verified local geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Topology
open scoped unitInterval UpperHalfPlane MatrixGroups
universe u v

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.External.ShortRegularNeighborhoodGeometry WP.V5.Stage1.SupportRelativeCandidate

/-- The local fiber separation and graph avoidance of the original
dart ribbons around one literal graph point. -/
def LocalDartRibbonAt {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)
    (R : NetworkRotation N) (F : NetworkDart N → C(I × I,X)) (x : X) : Prop :=
  ∃ (S : Set (NetworkDart N × I)) (V : Set X) (ε : ℝ),
    IsOpen S ∧ IsOpen V ∧ x ∈ V ∧ 0 < ε ∧
    (∀ p, dartPoint N p = x → p ∈ S) ∧
    (∀ p ∈ S, ∀ a : I, 0 < a.val → a.val < ε → F p.1 (p.2,a) ∈ V →
      F p.1 (p.2,a) ∉ N.support) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∀ a b : I,
      0 < a.val → a.val < ε → 0 < b.val → b.val < ε →
      F p.1 (p.2,a) ∈ V → F q.1 (q.2,b) ∈ V → F p.1 (p.2,a) = F q.1 (q.2,b) →
      Quot.mk (boundaryWalkRelation N R) p = Quot.mk (boundaryWalkRelation N R) q ∧ a = b

/-- Every positive radial cutoff still covers an ambient open
neighborhood of the given original graph point. -/
def DartRibbonCoversAt {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, v} X)
    (F : NetworkDart N → C(I × I,X)) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    V ⊆ ⋃ d, F d '' {p | p.2.val < ε}

/-- Eventually compatible original strips can be restricted to a common
radial width before the original quotient and its collar are formed. -/
theorem collared_neighborhood_of_eventual_local_dart_ribbons_with_marking {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : NetworkDart N → C(I × I,OrbitSurface Γ))
    (hGlue : ∀ d, ∀ᶠ r : I in 𝓝 (0 : I), F d (1,r) = F (R.face N d) (0,r))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support, LocalDartRibbonAt N R F x)
    (hCover : ∀ x ∈ N.support, DartRibbonCoversAt N F x)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      0 < r.val ∧ r.val < κ ∧
      frontier D.region = ⋃ d : NetworkDart N, range (fun s : I => F d (s, r)) ∧
      MarkedDartFrontierAt D R F r := by
  let W : Set I := {t | ∀ d : NetworkDart N, F d (1,t) = F (R.face N d) (0,t)}
  have hW : W ∈ 𝓝 (0 : I) := eventually_all.2 hGlue
  obtain ⟨η,hη,hηW⟩ := Metric.mem_nhds_iff.mp hW
  let a : I := ⟨min (η/2) 1,le_min (half_pos hη).le zero_le_one,min_le_right _ _⟩
  have ha : 0 < a.val := lt_min (half_pos hη) zero_lt_one
  have haη : a.val < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let f (d : NetworkDart N) : C(I × I,OrbitSurface Γ) :=
    ⟨fun p => F d (p.1,a*p.2),(F d).continuous.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))⟩
  have hfGlue (d : NetworkDart N) (t : I) : f d (1,t) = f (R.face N d) (0,t) := by
    have hB : a*t ∈ ball (0:I) η := by
      change dist (a.val*t.val) 0 < η
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg ha.le t.property.1)]
      exact ((mul_le_mul_of_nonneg_left t.property.2 ha.le).trans_eq (mul_one _)).trans_lt haη
    exact hηW hB d
  have hfFloor (d : NetworkDart N) (s : I) : f d (s,0) = dartPoint N (d,s) := by
    change F d (s,a*0) = _
    simpa only [mul_zero] using hFloor d s
  have hfLocal (x) (hx : x ∈ N.support) : LocalDartRibbonAt N R f x := by
    obtain ⟨S,V,κ,hS,hV,hxV,hκ,hZ,hAway,hInj⟩ := hLocal x hx
    refine ⟨S,V,κ/a.val,hS,hV,hxV,div_pos hκ ha,hZ,?_,?_⟩
    · intro p hp t ht₀ ht hV'
      have hLt : (a*t).val < κ := by
        change a.val*t.val < κ
        rw [mul_comm]
        exact (lt_div_iff₀ ha).mp ht
      exact hAway p hp (a*t) (mul_pos ha ht₀) hLt hV'
    · intro p hp q hq t u ht₀ ht hu₀ hu hpV hqV he
      have hT : (a*t).val < κ := by
        change a.val*t.val < κ
        rw [mul_comm]
        exact (lt_div_iff₀ ha).mp ht
      have hU' : (a*u).val < κ := by
        change a.val*u.val < κ
        rw [mul_comm]
        exact (lt_div_iff₀ ha).mp hu
      obtain ⟨hQ,hR⟩ := hInj p hp q hq (a*t) (a*u)
        (mul_pos ha ht₀) hT (mul_pos ha hu₀) hU' hpV hqV he
      exact ⟨hQ,Subtype.ext (mul_left_cancel₀ ha.ne' (congrArg Subtype.val hR))⟩
  have hfCover (x) (hx : x ∈ N.support) : DartRibbonCoversAt N f x := by
    intro κ hκ
    let cutoff := a.val * min κ 1
    have hcutoff : 0 < cutoff := mul_pos ha (lt_min hκ zero_lt_one)
    obtain ⟨V,hV,hxV,hSub⟩ := hCover x hx cutoff hcutoff
    refine ⟨V,hV,hxV,?_⟩
    intro y hy
    obtain ⟨d,⟨⟨s,t⟩,ht,rfl⟩⟩ := mem_iUnion.mp (hSub hy)
    have ht' : t.val < a.val * min κ 1 := ht
    have htA : t.val < a.val := ht'.trans_le
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans_eq (mul_one _))
    have htκ : t.val < κ * a.val := ht'.trans_le
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le).trans_eq (mul_comm _ _))
    let u : I := ⟨t.val/a.val,div_nonneg t.property.1 ha.le,(div_le_one ha).mpr htA.le⟩
    have hu : u.val < κ := (div_lt_iff₀ ha).mpr htκ
    have he : a*u = t := Subtype.ext (by
      change a.val*(t.val/a.val) = _
      rw [mul_comm,div_mul_cancel₀ _ ha.ne'])
    exact mem_iUnion.mpr ⟨d,⟨(s,u),hu,congrArg (fun r => F d (s,r)) he⟩⟩
  obtain ⟨D,r,hDU,hC,hr,hrκ,hFront,hMark⟩ :=
    collared_neighborhood_of_local_dart_ribbons_with_marking N R f hfGlue hfFloor U hU hSU
      hfLocal (fun η hη x hx => hfCover x hx η hη) κ hκ
  have hR : (a*r).val < κ := by
    change a.val*r.val < κ
    exact ((mul_le_mul_of_nonneg_right a.property.2 r.property.1).trans_eq (one_mul _)).trans_lt hrκ
  exact ⟨D,a*r,hDU,hC,mul_pos ha hr,hR,hFront,hMark⟩

/-- Eventually compatible original strips can be restricted to a common
radial width before the original quotient and its collar are formed. -/
theorem collared_neighborhood_of_eventual_local_dart_ribbons_with_frontier {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : NetworkDart N → C(I × I,OrbitSurface Γ))
    (hGlue : ∀ d, ∀ᶠ r : I in 𝓝 (0 : I), F d (1,r) = F (R.face N d) (0,r))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support, LocalDartRibbonAt N R F x)
    (hCover : ∀ x ∈ N.support, DartRibbonCoversAt N F x)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ (D : NeighborhoodData N) (r : I), D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      0 < r.val ∧ r.val < κ ∧
      frontier D.region = ⋃ d : NetworkDart N, range (fun s : I => F d (s, r)) := by
  obtain ⟨D,r,hDU,hC,hr,hrκ,hFront,_⟩ :=
    collared_neighborhood_of_eventual_local_dart_ribbons_with_marking N R F hGlue hFloor
      U hU hSU hLocal hCover κ hκ
  exact ⟨D,r,hDU,hC,hr,hrκ,hFront⟩

/-- The eventual endpoint joins yield the original collared neighborhood. -/
theorem collared_neighborhood_of_eventual_local_dart_ribbons {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N)
    (F : NetworkDart N → C(I × I,OrbitSurface Γ))
    (hGlue : ∀ d, ∀ᶠ r : I in 𝓝 (0 : I), F d (1,r) = F (R.face N d) (0,r))
    (hFloor : ∀ (d : NetworkDart N) (s : I), F d (s,0) = dartPoint N (d,s))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hSU : N.support ⊆ U)
    (hLocal : ∀ x ∈ N.support, LocalDartRibbonAt N R F x)
    (hCover : ∀ x ∈ N.support, DartRibbonCoversAt N F x) :
    ∃ D : NeighborhoodData N, D.region ⊆ U ∧ NeighborhoodSpineCollars D := by
  obtain ⟨D,_,hDU,hC,_,_,_⟩ := collared_neighborhood_of_eventual_local_dart_ribbons_with_frontier
    N R F hGlue hFloor U hU hSU hLocal hCover 1 one_pos
  exact ⟨D,hDU,hC⟩

end WP.V5.Stage1.GeodesicNeighborhood
