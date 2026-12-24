import Papers.WP.Proof.Geometry.SourceBorderedClassics.SourceOrbitEmbedding
import Papers.WP.Proof.Geometry.SourceBorderedClassics.EquivariantConvexSegment
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

/-! The original convex source keeps the literal loop homotopies, and a
trace-two deck class has arbitrarily short loops in that same source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.BorderedClassics
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Spectral.PlanarCutoffs WP.Critical.ShortConfiguration

variable (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S))

local instance sourceFreeHomotopyDeckDiscrete : DiscreteTopology l.group := source_lift_discrete S l
local instance sourceFreeHomotopyDeckFree : IsCancelSMul l.group ℍ := source_lift_free S l

/-- Restrict the actual projection to the original closed convex domain. -/
def domainProjection : C(S.domain, S.Point) :=
  ⟨fun z => S.project z, by
    have he : (fun z : S.domain => S.project z) = (sourceOrbitEquiv S l).symm ∘
        restrictedProjection l.group S.domain := by
      funext z
      rw [Function.comp_apply, ← sourceOrbitEquiv_project S l z.property,
        (sourceOrbitEquiv S l).symm_apply_apply]
    rw [he]
    exact (sourceOrbitEquiv S l).symm.continuous.comp
      (continuous_restrictedProjection l.group S.domain)⟩

theorem exists_source_deck_lift (f : ClosedLoop S.Point) :
    ∃ (F : C(unitInterval, ℍ)) (γ : l.group),
      (∀ t, F t ∈ S.domain) ∧
      OrbitSurface.projection l.group ∘ F = (sourceOrbitLoop S l f).map ∧
      F 1 = (γ : SL(2, ℝ)) • F 0 := by
  obtain ⟨F, γ, hF, hγ⟩ := FreeLoops.exists_deck_lift l.group (sourceOrbitLoop S l f)
  refine ⟨F, γ, fun t => ?_, hF, hγ⟩
  have ht : OrbitSurface.projection l.group (F t) ∈ imageDomain l.group S.domain := by
    change (OrbitSurface.projection l.group ∘ F) t ∈ _
    rw [congrFun hF t, ← sourceOrbit_range S l]
    exact mem_range_self (f.map t)
  obtain ⟨z, hz, he⟩ := ht
  obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff l.group z (F t)).mp he
  exact hg ▸ source_invariant S l g z hz

theorem source_freelyHomotopic_of_aligned_lifts (f g : ClosedLoop S.Point)
    (F G : C(unitInterval, ℍ)) (hFdom : ∀ t, F t ∈ S.domain)
    (hGdom : ∀ t, G t ∈ S.domain)
    (hF : OrbitSurface.projection l.group ∘ F = (sourceOrbitLoop S l f).map)
    (hG : OrbitSurface.projection l.group ∘ G = (sourceOrbitLoop S l g).map)
    (d : l.group) (hFend : F 1 = (d : SL(2, ℝ)) • F 0)
    (hGend : G 1 = (d : SL(2, ℝ)) • G 0) : f.FreelyHomotopic g := by
  let H (p : unitInterval × unitInterval) : S.domain :=
    ⟨physicalSegment (F p.2) (G p.2) p.1,
      physicalSegment_mem S.domain S.domain_convex (hFdom p.2) (hGdom p.2) p.1⟩
  have hH : Continuous H :=
    (continuous_physicalSegment.comp ((F.continuous.comp continuous_snd).prodMk
      (G.continuous.comp continuous_snd) |>.prodMk continuous_fst)).subtype_mk _
  refine ⟨{
    toFun := domainProjection S l ∘ H
    continuous_toFun := (domainProjection S l).continuous.comp hH
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun t => ?_
  }⟩
  · apply (sourceOrbit_isometry S l).injective
    change sourceOrbit S l (S.project (physicalSegment (F t) (G t) 0)) = _
    rw [physicalSegment_zero, sourceOrbit_project S l (hFdom t)]
    exact congrFun hF t
  · apply (sourceOrbit_isometry S l).injective
    change sourceOrbit S l (S.project (physicalSegment (F t) (G t) 1)) = _
    rw [physicalSegment_one, sourceOrbit_project S l (hGdom t)]
    exact congrFun hG t
  · apply (sourceOrbit_isometry S l).injective
    change sourceOrbit S l (S.project (H (t, 0)).val) =
      sourceOrbit S l (S.project (H (t, 1)).val)
    rw [sourceOrbit_project S l (H (t, 0)).property,
      sourceOrbit_project S l (H (t, 1)).property]
    change OrbitSurface.projection l.group (physicalSegment (F 0) (G 0) t) =
      OrbitSurface.projection l.group (physicalSegment (F 1) (G 1) t)
    rw [hFend, hGend, physicalSegment_smul]
    exact (OrbitSurface.projection_smul l.group d _).symm

theorem source_freelyHomotopic_of_full {f g : ClosedLoop S.Point}
    (h : (sourceOrbitLoop S l f).FreelyHomotopic (sourceOrbitLoop S l g)) :
    f.FreelyHomotopic g := by
  obtain ⟨F, γ, hFC, hF, hFend⟩ := exists_source_deck_lift S l f
  obtain ⟨G, δ, hGC, hG, hGend⟩ := exists_source_deck_lift S l g
  obtain ⟨c, hc⟩ := FreeLoops.conjugate_of_freelyHomotopic l.group _ _ h F G
    hF hG γ δ hFend hGend
  let F' : C(unitInterval, ℍ) := ⟨fun t => (c : SL(2, ℝ)) • F t,
    (continuous_const_smul (c : SL(2, ℝ))).comp F.continuous⟩
  apply source_freelyHomotopic_of_aligned_lifts S l f g F' G
    (fun t => source_invariant S l c _ (hFC t)) hGC ?_ hG δ ?_ hGend
  · funext t
    exact (OrbitSurface.projection_smul l.group c _).trans (congrFun hF t)
  · change (c : SL(2, ℝ)) • F 1 = (δ : SL(2, ℝ)) • ((c : SL(2, ℝ)) • F 0)
    rw [hFend, hc, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_smul, mul_smul, inv_smul_smul]

theorem source_unoriented_of_full {f g : ClosedLoop S.Point}
    (h : (sourceOrbitLoop S l f).UnorientedFreelyHomotopic (sourceOrbitLoop S l g)) :
    f.UnorientedFreelyHomotopic g := by
  rcases h with h | h
  · exact Or.inl (source_freelyHomotopic_of_full S l h)
  · exact Or.inr (source_freelyHomotopic_of_full S l (g := g.reverse) h)

private theorem continuous_fixed_physicalSegment (x y : ℍ) :
    Continuous (physicalSegment x y) := by
  let K : NNReal := ⟨dist x y, dist_nonneg⟩
  have hL : LipschitzWith K (physicalSegment x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [physicalSegment_dist]
    change dist (s : ℝ) (t : ℝ) * dist x y ≤ dist x y * dist (s : ℝ) (t : ℝ)
    rw [mul_comm]
  exact hL.continuous

private def source_segment_loop {x : ℍ} (hx : x ∈ S.domain) (γ : l.group) :
    ClosedLoop S.Point := by
  let y := (γ : SL(2, ℝ)) • x
  have hy : y ∈ S.domain := source_invariant S l γ x hx
  let G (t : unitInterval) : S.domain := ⟨physicalSegment x y t,
    physicalSegment_mem S.domain S.domain_convex hx hy t⟩
  have hG : Continuous G := (continuous_fixed_physicalSegment x y).subtype_mk _
  let M : C(unitInterval, S.Point) := (domainProjection S l).comp ⟨G, hG⟩
  refine ⟨M, ?_⟩
  change S.project (physicalSegment x y 0) = S.project (physicalSegment x y 1)
  rw [physicalSegment_zero, physicalSegment_one]
  exact (source_projection_eq_iff S l hx hy).mpr (OrbitSurface.projection_smul l.group γ x).symm

private theorem source_segment_loop_length {x : ℍ} (hx : x ∈ S.domain) (γ : l.group) :
    (source_segment_loop S l hx γ).length ≤ ENNReal.ofReal (dist x ((γ : SL(2, ℝ)) • x)) := by
  let y := (γ : SL(2, ℝ)) • x
  let K : NNReal := ⟨dist x y, dist_nonneg⟩
  let F : ℝ → OrbitSurface l.group := OrbitSurface.projection l.group ∘ borelHyperbolicSegment x y
  have hLip : LipschitzWith K F := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    apply (OrbitSurface.dist_projection_le l.group _ _).trans
    rw [(borelHyperbolicSegment_spec x y).2.2.2.1, mul_comm, Real.dist_eq]
    exact le_rfl
  have hB := hLip.lipschitzOnWith.comp_eVariationOn_le
    (g := fun t : unitInterval => (t : ℝ)) (s := univ) (mapsTo_univ _ _)
  rw [eVariationOn_unitInterval_val, mul_one, ENNReal.coe_nnreal_eq] at hB
  rw [← sourceOrbitLoop_length S l (source_segment_loop S l hx γ)]
  change eVariationOn (sourceOrbitLoop S l (source_segment_loop S l hx γ)).map univ ≤ _
  have he : ((sourceOrbitLoop S l (source_segment_loop S l hx γ)).map : unitInterval → _) =
      F ∘ (fun t : unitInterval => (t : ℝ)) := by
    funext t
    exact sourceOrbit_project S l
      (physicalSegment_mem S.domain S.domain_convex hx (source_invariant S l γ x hx) t)
  rw [he]
  exact hB

theorem source_deck_hyperbolic_of_positive (f : ClosedLoop S.Point)
    (hf : f.PositiveHomotopyLength)
    (F : C(unitInterval, ℍ)) (hFC : ∀ t, F t ∈ S.domain)
    (hF : OrbitSurface.projection l.group ∘ F = (sourceOrbitLoop S l f).map)
    (γ : l.group) (hFend : F 1 = (γ : SL(2, ℝ)) • F 0) :
    2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
  by_contra! h
  have ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2 :=
    le_antisymm h (FreeLoops.abs_trace_ge_two l.group γ)
  obtain ⟨ε, hε, hlower⟩ := hf
  have hShort : ∃ x ∈ S.domain, dist x ((γ : SL(2, ℝ)) • x) < ε := by
    by_cases hg : γ = 1
    · exact ⟨F 0, hFC 0, by simpa only [hg, Subgroup.coe_one, one_smul, dist_self] using hε⟩
    · exact FiniteCut.exists_small_parabolic_displacement_in_convex l.group S.domain
        (source_invariant S l) S.domain_convex (F 0) (hFC 0) γ hg ht ε hε
  obtain ⟨x, hx, hShort⟩ := hShort
  let y := (γ : SL(2, ℝ)) • x
  let g := source_segment_loop S l hx γ
  let G : C(unitInterval, ℍ) := ⟨physicalSegment x y,
    continuous_fixed_physicalSegment x y⟩
  have hGC (t : unitInterval) : G t ∈ S.domain :=
    physicalSegment_mem S.domain S.domain_convex hx (source_invariant S l γ x hx) t
  have hG : OrbitSurface.projection l.group ∘ G = (sourceOrbitLoop S l g).map := by
    funext t
    exact (sourceOrbit_project S l (hGC t)).symm
  have hGend : G 1 = (γ : SL(2, ℝ)) • G 0 := by
    change physicalSegment x y 1 = (γ : SL(2, ℝ)) • physicalSegment x y 0
    rw [physicalSegment_zero, physicalSegment_one]
  have hHom := source_freelyHomotopic_of_aligned_lifts S l f g F G
    hFC hGC hF hG γ hFend hGend
  have hSmall := source_segment_loop_length S l hx γ
  have hBig := hlower g (Or.inl hHom)
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hShort)) (hBig.trans hSmall)

end WP.V5.Stage1.BorderedClassics
