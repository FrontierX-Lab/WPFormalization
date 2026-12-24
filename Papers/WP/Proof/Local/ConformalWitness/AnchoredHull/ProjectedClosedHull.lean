import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalAxesHull
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalOuterCap
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalWallSeparation
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.ActualOrbitBallArea
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber
import Papers.WP.Proof.Geometry.ActualExteriorArc.PhysicalLength
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation

/-! A finite-area closed subset with compact boundary in a native subgroup
cover projects closedly to the original surface. Over any compact ambient
set, a thick escaping sequence would give disjoint fixed positive-area
balls in the finite-area subset. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicArea WP.Geometry.HyperbolicBoundary

private theorem original_hyperbolic_ball_preconnected (z : ℍ) (r : ℝ) :
    IsPreconnected (ball z r) := by
  let U := ball (0 : ℂ) (Real.tanh (r/2))
  let R := ball (0 : ℂ) 1
  have hUR : U ⊆ R := ball_subset_ball (Real.tanh_lt_one _).le
  have hPre : IsPreconnected ((Subtype.val : R → ℂ) ⁻¹' U) :=
    (convex_ball _ _).isPreconnected.preimage_of_isOpenMap Subtype.val_injective
      isOpen_ball.isOpenMap_subtype_val
      (fun y hy => ⟨⟨y,hUR hy⟩,rfl⟩)
  have hI : IsPreconnected (ball UpperHalfPlane.I r) := by
    have hSub := hPre.image _ cayleyHomeomorph.symm.continuous.continuousOn
    rw [cayleyHomeomorph.symm.image_eq_preimage_symm] at hSub
    change IsPreconnected (cayleyHomeomorph ⁻¹' ((Subtype.val : R → ℂ) ⁻¹' U)) at hSub
    convert hSub using 1
    ext w
    change w ∈ ball UpperHalfPlane.I r ↔ dist (cayley w) 0 < Real.tanh (r/2)
    rw [dist_zero_right]
    exact mem_ball_I_iff_norm_cayley_lt w r
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul a
  have he : e '' ball UpperHalfPlane.I r = ball z r := by
    ext w
    rw [e.image_eq_preimage_symm]
    change dist (a⁻¹ • w) UpperHalfPlane.I < r ↔ dist w z < r
    rw [← (isometry_smul ℍ a).dist_eq,smul_inv_smul,ha]
  rw [← he]
  exact hI.image _ e.continuous.continuousOn

private theorem original_orbit_ball_preconnected
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H]
    (y : OrbitSurface H) (r : ℝ) : IsPreconnected (ball y r) := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H y
  rw [← OrbitSurface.image_ball_projection H]
  exact (original_hyperbolic_ball_preconnected z r).image _
    (OrbitSurface.continuous_projection H).continuousOn

private theorem bounded_of_uniform_ball_mass
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (o : X) (S K : Set X) (hK : μ K ≠ ⊤)
    (r : ℝ) (hr : 0 < r) (m : ℝ≥0∞) (hm : m ≠ 0)
    (hBalls : ∀ x ∈ S, ball x r ⊆ K ∧ m ≤ μ (ball x r)) :
    Bornology.IsBounded S := by
  by_contra hBound
  have hFar (R : ℝ) : ∃ x ∈ S, R < dist x o := by
    by_contra! h
    exact hBound (isBounded_closedBall.subset (show S ⊆ closedBall o R from h))
  choose next hNext hNextFar using hFar
  let x : ℕ → X := fun n =>
    Nat.rec (next 0) (fun _ z => next (dist z o + 2*r)) n
  have hxS (n : ℕ) : x n ∈ S := by
    cases n
    · exact hNext 0
    · exact hNext _
  have hStep (n : ℕ) : dist (x n) o + 2*r < dist (x (n+1)) o := hNextFar _
  have hMono : StrictMono (fun n => dist (x n) o) := strictMono_nat_of_lt_succ (fun n => by
    have h := hStep n
    linarith only [h,hr])
  have hAbs (i j : ℕ) (hij : i < j) : 2*r < dist (x i) (x j) := by
    have hD := (hStep i).trans_le (hMono.monotone (Nat.succ_le_of_lt hij))
    have hT := dist_triangle (x j) (x i) o
    rw [dist_comm (x j) (x i)] at hT
    linarith only [hD,hT]
  let B (n : ℕ) := ball (x n) r
  have hDisLt (i j : ℕ) (hij : i < j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hz₁ : dist z (x i) < r := hz
    have hz₂ : dist z (x j) < r := hz'
    have hT := dist_triangle (x i) z (x j)
    rw [dist_comm (x i) z] at hT
    linarith only [hAbs i j hij,hz₁,hz₂,hT]
  have hPair : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hDisLt i j h
    · exact (hDisLt j i h).symm
  have hSub : (⋃ n, B n) ⊆ K := iUnion_subset fun n => (hBalls (x n) (hxS n)).1
  have hTot : μ (⋃ n, B n) = ∑' n, μ (B n) :=
    measure_iUnion hPair (fun _ => measurableSet_ball)
  have hInf : ⊤ ≤ μ K := calc
    ⊤ = ∑' (_ : ℕ), m := (ENNReal.tsum_const_eq_top_of_ne_zero hm).symm
    _ ≤ ∑' n, μ (B n) := ENNReal.tsum_le_tsum fun n => (hBalls (x n) (hxS n)).2
    _ = μ (⋃ n, B n) := hTot.symm
    _ ≤ μ K := measure_mono hSub
  exact hK (top_le_iff.mp hInf)

private theorem original_ambient_gap_over_compact
    (K : Subgroup SL(2, ℝ)) [DiscreteTopology K] [IsCancelSMul K ℍ]
    (A : Set (OrbitSurface K)) (hA : IsCompact A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℍ, OrbitSurface.projection K z ∈ A →
      ∀ γ : K, γ ≠ 1 → δ ≤ dist z (γ • z) := by
  let o := UpperHalfPlane.I
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (OrbitSurface.projection K o)).mp hA.isBounded
  obtain ⟨δ,hδ,hGap⟩ := compact_uniform_displacement_gap K (closedBall o R)
    (isCompact_closedBall o R) o
  refine ⟨δ,hδ,fun z hz γ hγ => ?_⟩
  have h : OrbitSurface.projection K z ∈ OrbitSurface.projection K '' closedBall o R := by
    rw [OrbitSurface.image_closedBall_projection]
    exact hR hz
  obtain ⟨w,hw,hwz⟩ := h
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff K w z).mp hwz
  let b := a⁻¹ * γ * a
  have hb : b ≠ 1 := by
    intro he
    apply hγ
    have hh := congrArg (fun g : K => a * g * a⁻¹) he
    simpa [b,mul_assoc] using hh
  have hD : dist w (b • w) = dist z (γ • z) := by
    rw [← (OrbitSurface.isometry_action K a).dist_eq]
    simp only [b,mul_smul,smul_inv_smul,ha]
  rw [← hD]
  exact hGap w hw b hb

/-- A genuine finite-area closed subset with compact physical boundary in
an actual subgroup surface has compact part over every compact set of the
original surface. No injectivity of the subgroup inclusion is required. -/
theorem original_finite_area_subset_compact_over_ambient
    (H K : Subgroup SL(2, ℝ)) [DiscreteTopology H] [DiscreteTopology K]
    [IsCancelSMul H ℍ] [IsCancelSMul K ℍ] (hHK : H ≤ K)
    (C : Set (OrbitSurface H)) (hC : IsClosed C) (hF : IsCompact (frontier C))
    (hVol : OrbitSurface.area H C ≠ ⊤)
    (A : Set (OrbitSurface K)) (hA : IsCompact A) :
    IsCompact (C ∩ (SubgroupLoops.inclusion H K hHK) ⁻¹' A) := by
  let ι := SubgroupLoops.inclusion H K hHK
  let S := C ∩ ι ⁻¹' A
  let o := OrbitSurface.projection H UpperHalfPlane.I
  obtain ⟨δ,hδ,hGap⟩ := original_ambient_gap_over_compact K A hA
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall o).mp hF.isBounded
  let E := S \ closedBall o (R + r)
  let m : ℝ≥0∞ := ENNReal.ofReal (2*Real.pi*(Real.cosh r-1))
  have hMpos : 0 < m := by
    apply ENNReal.ofReal_pos.mpr
    exact mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne'))
  have hEB (q : OrbitSurface H) (hq : q ∈ E) : ball q r ⊆ C := by
    have hAway (y : OrbitSurface H) (hy : y ∈ ball q r) : y ∉ frontier C := by
      intro hCont
      have hT := dist_triangle q y o
      have hY : dist y q < r := hy
      have hQ : ¬ dist q o ≤ R+r := hq.2
      have hY0 : dist y o ≤ R := hR hCont
      rw [dist_comm q y] at hT
      exact hQ (by linarith only [hT,hY,hY0])
    have hQin : q ∈ interior C :=
      (mem_interior_iff_notMem_frontier hq.1.1).mpr (hAway q (mem_ball_self hr))
    have hCov : ball q r ⊆ interior C ∪ Cᶜ := by
      intro y hy
      by_cases hY : y ∈ C
      · exact Or.inl ((mem_interior_iff_notMem_frontier hY).mpr (hAway y hy))
      · exact Or.inr hY
    exact ((original_orbit_ball_preconnected H q r).subset_left_of_subset_union
      isOpen_interior hC.isOpen_compl (disjoint_left.mpr fun _ h0 h1 => h1 (interior_subset h0))
      hCov ⟨q,mem_ball_self hr,hQin⟩).trans interior_subset
  have hMass (q : OrbitSurface H) (hq : q ∈ E) : OrbitSurface.area H (ball q r) = m := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H q
    have hz : OrbitSurface.projection K z ∈ A := hq.1.2
    apply OrbitSurface.area_ball_of_displacement H z r hr.le
    intro γ hγ
    let g : K := ⟨γ.val,hHK γ.property⟩
    have hg : g ≠ 1 := fun he => hγ (Subtype.ext (congrArg (fun k : K => (k : SL(2, ℝ))) he))
    change 2 * (δ/2) ≤ dist z (g • z)
    linarith only [hGap z hz g hg]
  have hE : Bornology.IsBounded E := bounded_of_uniform_ball_mass (OrbitSurface.area H)
    o E C hVol r hr m hMpos.ne' (fun q hq => ⟨hEB q hq,(hMass q hq).ge⟩)
  have hS : Bornology.IsBounded S :=
    (hE.union isBounded_closedBall).subset fun q hq =>
      em (q ∈ closedBall o (R+r)) |>.elim Or.inr (fun h => Or.inl ⟨hq,h⟩)
  exact isCompact_of_isClosed_isBounded
    (hC.inter (hA.isClosed.preimage (SubgroupLoops.inclusion H K hHK).continuous)) hS

/-- The original image of the entire finite-area subset is closed. -/
theorem original_finite_area_subset_closed_image
    (H K : Subgroup SL(2, ℝ)) [DiscreteTopology H] [DiscreteTopology K]
    [IsCancelSMul H ℍ] [IsCancelSMul K ℍ] (hHK : H ≤ K)
    (C : Set (OrbitSurface H)) (hC : IsClosed C) (hF : IsCompact (frontier C))
    (hVol : OrbitSurface.area H C ≠ ⊤) :
    IsClosed (SubgroupLoops.inclusion H K hHK '' C) := by
  let f := SubgroupLoops.inclusion H K hHK
  apply isClosed_of_closure_subset
  intro q hq
  let A := closedBall q 1
  let E := f '' (C ∩ f ⁻¹' A)
  have hClose : IsClosed E := ((original_finite_area_subset_compact_over_ambient H K hHK
    C hC hF hVol A (isCompact_closedBall _ _)).image
      (SubgroupLoops.inclusion H K hHK).continuous).isClosed
  have hIn : q ∈ closure E := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨y,hy,⟨v,hv,rfl⟩⟩ := mem_closure_iff_nhds.mp hq (U ∩ ball q 1)
      (inter_mem hU (ball_mem_nhds _ zero_lt_one))
    exact ⟨f v,hy.1,⟨v,⟨hv,ball_subset_closedBall hy.2⟩,rfl⟩⟩
  rw [hClose.closure_eq] at hIn
  exact image_mono inter_subset_left hIn

open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
  (Ω : Set (OrbitSurface l.group)) (x : ℍ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "H" => componentGroup l.group Ω x
local notation "G" => originalDomainPSLGroup Γ l Ω x
local notation "C" => CoreCover.coreDomain G
local notation "Y" => SubgroupLoops.inclusion H l.group (componentGroup_le l.group Ω x) '' imageDomain H C

/-- The projection of the actual closed axial hull has its original
closed, regular and connected-interior properties in the ambient surface.
Finite area and compact boundary come from the registered ordinary core
geometry; closedness of the image is derived from actual physical balls. -/
theorem actual_original_projected_axes_hull_regular
    (hFG : Subgroup.FG G) (hNonElem : ¬ IsCyclic G) :
    IsClosed Y ∧ closure (interior Y) = Y ∧ IsConnected (interior Y) := by
  let g := originalDomainCoherentLift Γ l Ω x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ l.group (componentGroup_le l.group Ω x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ l.group (componentGroup_le l.group Ω x)
  let : DiscreteTopology G := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l Ω x)
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro a z ha
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l Ω x)
    apply (Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l Ω x))
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha
  obtain ⟨⟨p,hp⟩,_,hArea,hB⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry G g hFG hNonElem
  have hCin : Invariant H C := FGCore.core_invariant G g
  have hC : IsClosed C := CoreCover.coreDomain_closed G
  have hC' : IsClosed (imageDomain H C) := imageDomain_closed H C hCin hC
  have hCF : IsCompact (frontier (imageDomain H C)) := by
    rw [← CompactCoreBoundary.projected_frontier_eq H C hCin]
    exact hB
  have hYC : IsClosed Y := original_finite_area_subset_closed_image H l.group
    (componentGroup_le l.group Ω x) (imageDomain H C) hC' hCF hArea
  rw [original_projected_axes_hull_eq Γ l Ω x] at hYC ⊢
  let f := OrbitSurface.projection l.group
  have hOpen := (OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap
  have hCont := OrbitSurface.continuous_projection l.group
  have hI : f '' interior C ⊆ interior (f '' C) :=
    interior_maximal (image_mono interior_subset) (hOpen _ isOpen_interior)
  have hConv := CoreCover.coreDomain_convex G
  have hDense : f '' C ⊆ closure (f '' interior C) := by
    conv_lhs => rw [← CoreDoubleSeam.closure_interior_domain C hC hConv p hp]
    exact image_closure_subset_closure_image hCont
  have hPre : IsPreconnected (f '' interior C) :=
    (CoreInterior.geodesic_convex_interior_preconnected C hConv).image _ hCont.continuousOn
  exact ⟨hYC,Subset.antisymm (closure_minimal interior_subset hYC)
    (hDense.trans (closure_mono hI)),
    ⟨⟨f p,hI ⟨p,hp,rfl⟩⟩,hPre.subset_closure hI (interior_subset.trans hDense)⟩⟩

open WP.External.HyperbolicPacking PrimitiveAxisBridge

/-- Taking the least ambient period preserves the full projected trace of every
native axis, including when the native period is a proper multiple. -/
private theorem ambient_primitive_axis_of_native
    (A K : Subgroup SL(2, ℝ)) [IsCancelSMul A ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]
    (hAK : A ≤ K) (c : Classes.Primitive A) :
    ∃ v : PrimitiveAxis (DeckGroup K) univ, v.axis = (Classes.representative A c).axis := by
  let u := Classes.representative A c
  let a := (deckEquiv A).symm u.deck
  let b : K := Subgroup.inclusion hAK a
  have hDeck : u.deck = deckEquiv A a := ((deckEquiv A).apply_symm_apply u.deck).symm
  have hTranslate (t : ℝ) : (b : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    have h := u.translates t
    rw [hDeck, deckEquiv_apply] at h
    exact h
  obtain ⟨q, hq, -⟩ := Axial.Periods.exists_positive_generator K u.axis u.isometry
    u.period u.period_pos ⟨b, hTranslate⟩
  obtain ⟨g, hg⟩ := hq.1.1
  let v : PrimitiveAxis (DeckGroup K) univ :=
    { deck := deckEquiv K g
      axis := u.axis
      isometry := u.isometry
      period := q
      period_pos := hq.1.2
      translates := fun t => by rw [deckEquiv_apply]; exact hg t
      in_domain := fun _ => mem_univ _
      primitive := by
        intro η m hm he
        apply Axial.PrimitiveRoots.primitive_of_least_shift K _ u.isometry g q hq hg
          ((deckEquiv K).symm η) m hm
        simpa only [map_pow, MulEquiv.symm_apply_apply] using congrArg (deckEquiv K).symm he }
  exact ⟨v, rfl⟩

/-- The actual ambient wall catalogue also retains its inherited embedding
when the defining component is a lift of a nonempty open set. -/
private theorem actual_original_projected_axes_hull_wall_catalogue_with_geometry
    (hFG : Subgroup.FG G) (hNonElem : ¬ IsCyclic G) :
    ∃ F : Finset (Classes.Primitive l.group),
      (⋃ c ∈ F, Classes.trace l.group c) = OrbitSurface.projection l.group '' frontier C ∧
      (frontier Y ⊆ ⋃ c ∈ F, Classes.trace l.group c) ∧
      (IsOpen Ω → OrbitSurface.projection l.group x ∈ Ω →
        (∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
          (Ico 0 (Classes.length l.group c))) ∧
        ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) := by
  classical
  let g := originalDomainCoherentLift Γ l Ω x
  let hHK := componentGroup_le l.group Ω x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ l.group hHK
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ l.group hHK
  let : DiscreteTopology G := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l Ω x)
  let : IsCancelSMul G ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro a z ha
    let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l Ω x)
    apply (Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l Ω x))
    rw [map_one]
    exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha
  obtain ⟨_, hGeo, _, hCompact⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry G g hFG hNonElem
  have hInv : Invariant H C := FGCore.core_invariant G g
  have hC : IsClosed C := CoreCover.coreDomain_closed G
  have hB := CompactCoreBoundary.boundary_compact_of_projected_frontier H C hInv hC hCompact
  let N := CompactCoreBoundary.boundaryClasses H C hInv hC hGeo hB
  let v (c : Classes.Primitive H) := (ambient_primitive_axis_of_native H l.group hHK c).choose
  let f (c : Classes.Primitive H) := Classes.classOf l.group (v c)
  have hAxis (c : Classes.Primitive H) : (v c).axis = (Classes.representative H c).axis :=
    (ambient_primitive_axis_of_native H l.group hHK c).choose_spec
  have hf (c : Classes.Primitive H) :
      Classes.trace l.group (f c) = OrbitSurface.projection l.group '' range (Classes.representative H c).axis := by
    rw [show f c = Classes.classOf l.group (v c) from rfl, Classes.trace_classOf, hAxis]
  have hFrontier (c : Classes.Primitive H) (hc : c ∈ N) :
      range (Classes.representative H c).axis ⊆ frontier C := by
    have hTrace := (CompactCoreBoundary.mem_boundaryClasses H C hInv hC hGeo hB c).mp hc
    intro z hz
    rw [← preimage_frontier H C hInv]
    exact hTrace ⟨z, hz, rfl⟩
  have hTrace (c : Classes.Primitive H) :
      SubgroupLoops.inclusion H l.group hHK '' Classes.trace H c = Classes.trace l.group (f c) := by
    rw [hf]
    change SubgroupLoops.inclusion H l.group hHK ''
      (OrbitSurface.projection H '' range (Classes.representative H c).axis) = _
    rw [image_image]
    rfl
  have hWall := CompactCoreBoundary.boundaryClasses_union H C hInv hC hGeo hB
  let F := N.image f
  have hUnion : (⋃ c ∈ F, Classes.trace l.group c) =
      OrbitSurface.projection l.group '' frontier C := by
    calc
      _ = SubgroupLoops.inclusion H l.group hHK '' (⋃ c ∈ N, Classes.trace H c) := by
        ext y
        constructor
        · intro hy
          obtain ⟨d, hd, hy⟩ := mem_iUnion₂.mp hy
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
          rw [← hTrace] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          exact ⟨z, mem_iUnion₂.mpr ⟨c, hc, hz⟩, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨c, hc, hz⟩ := mem_iUnion₂.mp hz
          exact mem_iUnion₂.mpr ⟨f c, Finset.mem_image.mpr ⟨c, hc, rfl⟩,
            (hTrace c) ▸ ⟨z, hz, rfl⟩⟩
      _ = _ := by
        rw [show (⋃ c ∈ N, Classes.trace H c) = frontier (imageDomain H C) from hWall,
          ← CompactCoreBoundary.projected_frontier_eq H C hInv, image_image]
        rfl
  refine ⟨F, hUnion, ?_, ?_⟩
  · rw [hUnion]
    have hClosed := (actual_original_projected_axes_hull_regular Γ l Ω x hFG hNonElem).1
    rw [original_projected_axes_hull_eq Γ l Ω x] at hClosed ⊢
    intro y hy
    rw [frontier, hClosed.closure_eq] at hy
    obtain ⟨z, hz, rfl⟩ := hy.1
    refine ⟨z, ⟨subset_closure hz, fun h => hy.2 ?_⟩, rfl⟩
    exact interior_maximal (image_mono interior_subset)
      ((OrbitSurface.isOpenQuotientMap_projection l.group).isOpenMap _ isOpen_interior)
      ⟨z, h, rfl⟩
  · intro hΩ hx
    constructor
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      let w := Classes.representative l.group (f d)
      have hrel := (Classes.class_eq_iff l.group (v d) w).mp
        (Classes.class_representative l.group (f d)).symm
      apply FreeLoops.injOn_Ico_of_period_congruence _ _ w.period_pos
      apply FreeLoops.primitiveAxis_congruence_of_relation l.group (v d) w hrel
      exact original_ambient_wall_primitive_congruence l.group Ω x hΩ hx C hInv hGeo
        (Classes.representative H d) (hFrontier d hd) (v d) (congrArg range (hAxis d))
    · intro c hc d hd hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hd
      exact original_ambient_wall_classes_disjoint l.group Ω x hΩ hx C hInv hGeo
        (Classes.representative H a) (Classes.representative H b) (hFrontier a ha) (hFrontier b hb)
        (v a) (v b) (congrArg range (hAxis a)) (congrArg range (hAxis b)) hne

/-- The full projected native wall catalogue covers the actual ambient
frontier, with possible interior sheets omitted only at the next step. -/
theorem actual_original_projected_axes_hull_wall_catalogue
    (hFG : Subgroup.FG G) (hNonElem : ¬ IsCyclic G) :
    ∃ F : Finset (Classes.Primitive l.group),
      (⋃ c ∈ F, Classes.trace l.group c) = OrbitSurface.projection l.group '' frontier C ∧
      frontier Y ⊆ ⋃ c ∈ F, Classes.trace l.group c := by
  obtain ⟨F, hUnion, hCover, -⟩ :=
    actual_original_projected_axes_hull_wall_catalogue_with_geometry Γ l Ω x hFG hNonElem
  exact ⟨F, hUnion, hCover⟩

/-- The actual projected hull of the original domain has a finite embedded
geodesic frontier. No matching old boundary loops are needed for this
conclusion. Old-loop matching is a separate perimeter issue. -/
theorem actual_original_projected_axes_hull_frontier_multicurve
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hFG : Subgroup.FG G) (hNonElem : ¬ IsCyclic G) :
    ∃ F : Finset (Classes.Primitive l.group),
      frontier Y = (⋃ c ∈ F, Classes.trace l.group c) ∧
      (∀ c ∈ F, Classes.trace l.group c ⊆ OrbitSurface.projection l.group '' frontier C) ∧
      (∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c))) ∧
      ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  classical
  obtain ⟨B, hUnion, hCover, hGeom⟩ :=
    actual_original_projected_axes_hull_wall_catalogue_with_geometry Γ l Ω x hFG hNonElem
  obtain ⟨hSimple, hDisjoint⟩ := hGeom hΩ hx
  have hWall (c : Classes.Primitive l.group) (hc : c ∈ B) :
      Classes.trace l.group c ⊆ OrbitSurface.projection l.group '' frontier C := by
    rw [← hUnion]
    exact fun p hp => mem_iUnion₂.mpr ⟨c, hc, hp⟩
  have hIn (c : Classes.Primitive l.group) (hc : c ∈ B) : Classes.trace l.group c ⊆ Y := by
    rw [original_projected_axes_hull_eq Γ l Ω x]
    exact (hWall c hc).trans (image_mono (CoreCover.coreDomain_closed G).frontier_subset)
  have hClosed := (actual_original_projected_axes_hull_regular Γ l Ω x hFG hNonElem).1
  refine ⟨B.filter (fun c => (frontier Y ∩ Classes.trace l.group c).Nonempty),
    actual_frontier_eq_visible_geodesic_traces l.group Y hClosed B hCover hIn hSimple hDisjoint,
    fun c hc => hWall c (Finset.mem_filter.mp hc).1,
    fun c hc => hSimple c (Finset.mem_filter.mp hc).1,
    fun c hc d hd => hDisjoint c (Finset.mem_filter.mp hc).1 d (Finset.mem_filter.mp hd).1⟩

/-- The actual ambient frontier has finite physical one-dimensional measure
before its embedded components are individually identified. -/
theorem actual_original_projected_axes_hull_frontier_h1_lt_top
    (hFG : Subgroup.FG G) (hNonElem : ¬ IsCyclic G) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group)) (frontier Y) < ⊤ := by
  classical
  obtain ⟨F, _, hF⟩ := actual_original_projected_axes_hull_wall_catalogue Γ l Ω x hFG hNonElem
  let ν := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group))
  have hTerm (c : Classes.Primitive l.group) : ν (Classes.trace l.group c) < ⊤ := by
    let u := Classes.representative l.group c
    rw [FiniteCut.trace_eq_projection_fundamentalSegment]
    change ν (OrbitSurface.projection l.group '' (u.axis '' Icc 0 (Classes.length l.group c))) < ⊤
    rw [image_image]
    have hLip := ExteriorArc.projected_geodesic_lipschitz l.group u.axis u.isometry
    have hb := hLip.hausdorffMeasure_image_le (d := 1) zero_le_one (Icc 0 (Classes.length l.group c))
    simp only [ENNReal.coe_one, ENNReal.rpow_one, one_mul, hausdorffMeasure_real,
      Real.volume_Icc, sub_zero] at hb
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hBound (T : Finset (Classes.Primitive l.group)) :
      ν (⋃ c ∈ T, Classes.trace l.group c) < ⊤ := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert c T hc ih =>
        rw [Finset.set_biUnion_insert]
        exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hTerm c, ih⟩)
  exact (measure_mono hF).trans_lt (hBound F)

end WP.V5.Local.ConformalWitness.AnchoredHull
