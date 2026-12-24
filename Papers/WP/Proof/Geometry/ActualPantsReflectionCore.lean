import Papers.WP.Proof.Geometry.ActualPantsMarkedReflectionDeck
import Papers.WP.Proof.Local.RankTwo.ActualCoreTopology
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Papers.WP.Proof.Spectral.Funnel.PingPong.FinitelyGeneratedParabolicGroup

/-! Finite actual convex cores for the marked, discrete reflection decks. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology IsMulCommutative
open Set Metric

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.RankTwo
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Spectral.FunnelPingPongProof (free_bool_generators_not_commute)

private def effectiveReflectionMap (Δ : Subgroup SL(2, ℝ)) : Δ →* PSL2 :=
  (QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))).comp Δ.subtype

def effectiveReflectionDeck (Δ : Subgroup SL(2, ℝ)) : Subgroup PSL2 :=
  (effectiveReflectionMap Δ).range

private theorem effectiveReflectionMap_injective (Δ : Subgroup SL(2, ℝ))
    [IsCancelSMul Δ ℍ] : Function.Injective (effectiveReflectionMap Δ) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply IsCancelSMul.eq_one_of_smul (x := UpperHalfPlane.I)
  change effectiveReflectionMap Δ g • UpperHalfPlane.I = UpperHalfPlane.I
  rw [hg, one_smul]

/-- The supplied original SL deck is itself the coherent lift of its
effective action. -/
def effectiveReflectionDeck_lift (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] :
    SL2Lift (effectiveReflectionDeck Δ) where
  group := Δ
  equivalence := MonoidHom.ofInjective (effectiveReflectionMap_injective Δ)
  projects _ := rfl

theorem effectiveReflectionDeck_discrete (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] : DiscreteTopology (effectiveReflectionDeck Δ) := by
  let G := effectiveReflectionDeck Δ
  let o := UpperHalfPlane.I
  let r := displacementGap Δ o
  let f : G → ℝ := fun g => dist o ((g : PSL2) • o)
  have hf : Continuous f := continuous_const.dist
    (continuous_subtype_val.smul continuous_const)
  have hOpen : IsOpen {g : G | f g < r} := isOpen_lt hf continuous_const
  apply discreteTopology_of_isOpen_singleton_one
  have he : {g : G | f g < r} = {1} := by
    ext g
    change f g < r ↔ g = 1
    constructor
    · intro hg
      obtain ⟨a, ha⟩ := g.property
      have hFix : f g = dist o (a • o) := by
        change dist o ((g : PSL2) • o) = dist o ((effectiveReflectionMap Δ a) • o)
        rw [ha]
      by_contra hn
      have ha' : a ≠ 1 := by
        intro h
        apply hn
        apply Subtype.ext
        rw [← ha, h, map_one, Subgroup.coe_one]
      exact (displacementGap_le_mover Δ o a ha').not_gt (hFix ▸ hg)
    · rintro rfl
      change dist o ((1 : PSL2) • o) < r
      rw [one_smul, dist_self]
      exact displacementGap_pos Δ o
  exact he ▸ hOpen

theorem effectiveReflectionDeck_free (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] :
    IsCancelSMul (effectiveReflectionDeck Δ) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x hg
  obtain ⟨a, ha⟩ := g.property
  have he : a • x = x := by
    change effectiveReflectionMap Δ a • x = x
    rw [ha]
    exact hg
  apply Subtype.ext
  rw [← ha, IsCancelSMul.eq_one_of_smul he, map_one, Subgroup.coe_one]

private def effectiveReflectionSurface (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] (f : FreeGroup Bool ≃* Δ) : SurfaceGroup := by
  let G := effectiveReflectionDeck Δ
  letI : DiscreteTopology G := effectiveReflectionDeck_discrete Δ
  let e := f.trans (effectiveReflectionDeck_lift Δ).equivalence
  refine ⟨⟨{toSubgroup := G, isClosed' := Subgroup.isClosed_of_discreteTopology}⟩,
    (show DiscreteTopology G from inferInstance), ?_⟩
  intro a n hn ha
  have hPow : (e.symm a) ^ n = 1 := by
    rw [← map_pow, ha, map_one]
  have he : e.symm a = 1 := (pow_eq_one_iff_left (Nat.ne_of_gt hn)).mp hPow
  exact e.symm.injective (he.trans (map_one _).symm)

private theorem free_pair_generates {G : Type*} [Group G] (e : FreeGroup Bool ≃* G) :
    Subgroup.closure ({e (FreeGroup.of true), e (FreeGroup.of false)} : Set G) = ⊤ := by
  have hS : e.toMonoidHom '' Set.range (FreeGroup.of : Bool → FreeGroup Bool) =
      {e (FreeGroup.of true), e (FreeGroup.of false)} := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      cases i <;> simp
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨_, ⟨true, rfl⟩, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨_, ⟨false, rfl⟩, rfl⟩
  rw [← hS, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr e.surjective

/-- The rank-two reflection deck has a genuine finite-area convex core on
its original quotient, with the exact rank-two topological alternatives. -/
theorem effectiveReflectionDeck_core_geometry (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (f : FreeGroup Bool ≃* Δ) :
    let G := effectiveReflectionDeck Δ
    letI : DiscreteTopology G := effectiveReflectionDeck_discrete Δ
    letI : IsCancelSMul G ℍ := effectiveReflectionDeck_free Δ
    (interior (CoreCover.coreDomain G)).Nonempty ∧
      ConvexDomain.LocallyGeodesicBoundary (CoreCover.coreDomain G) ∧
      OrbitSurface.area Δ (ConvexDomain.imageDomain Δ (CoreCover.coreDomain G)) ≠ ⊤ ∧
      IsCompact (OrbitSurface.projection Δ '' frontier (CoreCover.coreDomain G)) := by
  let G := effectiveReflectionDeck Δ
  let : DiscreteTopology G := effectiveReflectionDeck_discrete Δ
  let : IsCancelSMul G ℍ := effectiveReflectionDeck_free Δ
  let l := effectiveReflectionDeck_lift Δ
  let e := f.trans l.equivalence
  have hfg : G.FG := by
    rw [← Group.fg_iff_subgroup_fg]
    exact Group.fg_iff.mpr ⟨_, free_pair_generates e, (Set.finite_singleton _).insert _⟩
  have hnc : ¬ IsCyclic G := by
    intro hc
    let : IsCyclic (FreeGroup Bool) := isCyclic_of_injective e.toMonoidHom e.injective
    exact free_bool_generators_not_commute (mul_comm _ _)
  exact WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry G l hfg hnc

/-- The same core yields the original bordered surface and exact Euler
characteristic. Its ends have the actual cusp-class and frontier counts. -/
theorem effectiveReflectionDeck_bordered_geometry (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (f : FreeGroup Bool ≃* Δ) :
    let G := effectiveReflectionDeck Δ
    letI : DiscreteTopology G := effectiveReflectionDeck_discrete Δ
    letI : IsCancelSMul G ℍ := effectiveReflectionDeck_free Δ
    ∃ B : WP.External.HyperbolicPacking.BorderedGeometry.{0, 0},
      B.surface.domain = CoreCover.coreDomain G ∧ B.surface.Γ = PrimitiveAxisBridge.DeckGroup Δ ∧
      B.negativeEuler = 1 ∧ B.surface.area univ = ENNReal.ofReal (2 * Real.pi) ∧
      B.cusps = Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass Δ) ∧
      B.boundaries =
        Nat.card (ConnectedComponents (ConvexDomain.boundary Δ (CoreCover.coreDomain G))) ∧
      ((B.genus = 0 ∧ B.cusps + B.boundaries = 3) ∨
        (B.genus = 1 ∧ B.cusps + B.boundaries = 1)) := by
  let T := effectiveReflectionSurface Δ f
  let l : SL2Lift (Deck T) := effectiveReflectionDeck_lift Δ
  let e := f.trans l.equivalence
  let a := e (FreeGroup.of true)
  let b := e (FreeGroup.of false)
  have hGen : Subgroup.closure ({a, b} : Set (Deck T)) = ⊤ := free_pair_generates e
  have hNon : ¬Commute a b := by
    intro h
    apply free_bool_generators_not_commute
    apply e.injective
    simpa only [map_mul] using h.eq
  have H := two_generated_actual_core_topological_type T l a b hGen hNon
  dsimp only at H
  obtain ⟨hSurface, hEuler, hCusp, hBound, hType⟩ := H
  rename_i B
  refine ⟨_, ?_, ?_, hEuler, ?_, hCusp, hBound, hType⟩
  · rw [hSurface]
    rfl
  · rw [hSurface]
    rfl
  · rw [WP.External.HyperbolicPacking.BorderedGeometry.gauss_bonnet,
      hEuler, Nat.cast_one, mul_one]

end WP.V5.Local.BorderedSource
