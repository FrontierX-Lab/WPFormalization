import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.ComponentTransport
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndHyperbolic
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy
import Papers.WP.Proof.Geometry.ParabolicPowerFrame
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The elementary geodesic facts used before and during Appendix T, Lemma T.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.OriginalGeodesics

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open Axial Axial.Classification Axial.Uniqueness Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def lineLift (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) : C(unitInterval, ℍ) :=
  ⟨fun t => a ((t : ℝ) * P), ha.continuous.comp (continuous_subtype_val.mul_const P)⟩

/-- Traverse one period of an actual projected isometric line. -/
def periodicLineLoop (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ)
    (hP : Function.Periodic (OrbitSurface.projection Γ ∘ a) P) :
    ClosedLoop (OrbitSurface Γ) where
  map := ⟨OrbitSurface.projection Γ ∘ lineLift a ha P,
    (OrbitSurface.continuous_projection Γ).comp (lineLift a ha P).continuous⟩
  closed := by
    change OrbitSurface.projection Γ (a (0 * P)) = OrbitSurface.projection Γ (a (1 * P))
    simpa only [zero_mul,one_mul,Function.comp_apply,zero_add] using (hP 0).symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem lineLift_endpoint (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (g : Γ)
    (h : ∀ t, (g : SL(2, ℝ)) • a t = a (t + P)) :
    lineLift a ha P 1 = (g : SL(2, ℝ)) • lineLift a ha P 0 := by
  change a (1 * P) = (g : SL(2, ℝ)) • a (0 * P)
  simpa only [zero_mul,one_mul,zero_add] using (h 0).symm

/-- An arbitrary actual positively periodic isometric line is the axis of
its true covering transformation, with its given physical period. -/
theorem periodic_line_eq_hyperbolic_axis (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ)
    (hP : 0 < P) (hp : Function.Periodic (OrbitSurface.projection Γ ∘ a) P) :
    ∃ (g : Γ) (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|),
      range a = range (hyperbolicAxis g hg) ∧ P = translationLength (g : SL(2, ℝ)) := by
  obtain ⟨g,hg⟩ := (Axial.Periods.periodic_iff_mem_shifts Γ a ha.continuous P).mp hp
  have hHyp := hyperbolic_of_positive_axis g a ha P hP hg
  exact ⟨g,hHyp,range_axis_eq g hHyp a ha P hP hg,period_eq_translationLength g a ha P hP hg⟩

/-- Geodesics in the same original free class differ only by a shift of
origin in the projected unit-speed parametrization. The geodesics can have arbitrary
origins and positive periods, including repeated traversals. -/
theorem periodic_geodesic_eq_shift_of_freelyHomotopic (a b : ℝ → ℍ)
    (ha : Isometry a) (hb : Isometry b) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hp : Function.Periodic (OrbitSurface.projection Γ ∘ a) P)
    (hq : Function.Periodic (OrbitSurface.projection Γ ∘ b) Q)
    (h : (periodicLineLoop Γ a ha P hp).FreelyHomotopic (periodicLineLoop Γ b hb Q hq)) :
    P = Q ∧ ∃ s : ℝ, ∀ t : ℝ,
      OrbitSurface.projection Γ (b t) = OrbitSurface.projection Γ (a (t + s)) := by
  obtain ⟨g,hg⟩ := (Axial.Periods.periodic_iff_mem_shifts Γ a ha.continuous P).mp hp
  obtain ⟨d,hd⟩ := (Axial.Periods.periodic_iff_mem_shifts Γ b hb.continuous Q).mp hq
  obtain ⟨c,hc⟩ := FreeLoops.conjugate_of_freelyHomotopic Γ _ _ h
    (lineLift a ha P) (lineLift b hb Q) rfl rfl g d
    (lineLift_endpoint Γ a ha P g hg) (lineLift_endpoint Γ b hb Q d hd)
  let A (t : ℝ) : ℍ := (c : SL(2, ℝ)) • a t
  have hA : Isometry A := (isometry_smul ℍ (c : SL(2, ℝ))).comp ha
  have hc' : (d : SL(2, ℝ)) = (c : SL(2, ℝ)) * (g : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹ :=
    congrArg Subtype.val hc
  have hMove (t : ℝ) : (d : SL(2, ℝ)) • A t = A (t + P) := by
    change (d : SL(2, ℝ)) • ((c : SL(2, ℝ)) • a t) = (c : SL(2, ℝ)) • a (t + P)
    rw [hc',mul_smul,mul_smul,inv_smul_smul,hg]
  obtain ⟨s,hs⟩ := FreeLoops.axes_eq_shift d A b hA hb P Q hP hQ hMove hd
  have hProj (t : ℝ) : OrbitSurface.projection Γ (b t) = OrbitSurface.projection Γ (a (t + s)) := by
    rw [hs]
    exact OrbitSurface.projection_smul Γ c _
  exact ⟨(period_eq_translationLength d A hA P hP hMove).trans
    (period_eq_translationLength d b hb Q hQ hd).symm, s, hProj⟩

/-- An original free homotopy between closed geodesics preserves their
physical trace and their period. The geodesics can have arbitrary
origins and positive periods, including repeated traversals. -/
theorem periodic_geodesic_trace_eq_of_freelyHomotopic (a b : ℝ → ℍ)
    (ha : Isometry a) (hb : Isometry b) (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q)
    (hp : Function.Periodic (OrbitSurface.projection Γ ∘ a) P)
    (hq : Function.Periodic (OrbitSurface.projection Γ ∘ b) Q)
    (h : (periodicLineLoop Γ a ha P hp).FreelyHomotopic (periodicLineLoop Γ b hb Q hq)) :
    OrbitSurface.projection Γ '' range a = OrbitSurface.projection Γ '' range b ∧ P = Q := by
  obtain ⟨hPeriod,s,hProj⟩ :=
    periodic_geodesic_eq_shift_of_freelyHomotopic Γ a b ha hb P Q hP hQ hp hq h
  refine ⟨?_,hPeriod⟩
  ext z
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨b (t - s),mem_range_self _, by rw [hProj,sub_add_cancel]⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨a (t + s),mem_range_self _,(hProj t).symm⟩

private theorem axis_deck_mem_region (U : Set (OrbitSurface Γ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (h : ∀ t, OrbitSurface.projection Γ (hyperbolicAxis γ hγ t) ∈ U) :
    γ ∈ subregionDeckGroup Γ U (hyperbolicAxis γ hγ 0) (h 0) := by
  apply (mem_subregionDeckGroup_iff_joinedIn Γ U _ (h 0) γ).mpr
  exact ⟨Loops.axisPath Γ γ hγ,fun t => h _⟩

/-- A contractible disk in the actual quotient cannot contain a closed geodesic. -/
private theorem no_axis_in_contractible_disk (U : Set (OrbitSurface Γ)) [ContractibleSpace U]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (h : ∀ t, OrbitSurface.projection Γ (hyperbolicAxis γ hγ t) ∈ U) : False := by
  let : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
  obtain ⟨c,hc⟩ := axis_deck_mem_region Γ U γ hγ h
  have hc1 : c = 1 := Subsingleton.elim _ _
  have he : MulOpposite.op γ = 1 := by
    rw [hc1,map_one] at hc
    exact hc.symm
  have h1 : γ = 1 := MulOpposite.op_injective he
  exact hyperbolic_smul_ne γ hγ UpperHalfPlane.I (by simp [h1])

private theorem trace_parabolic_power (p γ : Γ) (hp : p ≠ 1)
    (ht : |Matrix.trace (p : SL(2, ℝ)).val| = 2) (hmem : γ ∈ Subgroup.zpowers p) :
    |Matrix.trace (γ : SL(2, ℝ)).val| = 2 := by
  obtain ⟨P,δ,q,m,hq,_hm,hForm,_hShift,_hTrace,_hPrim,hRoot,_⟩ :=
    exists_actual_parabolic_cusp_frame Γ p hp ht
  have hpδ : p ∈ Subgroup.zpowers δ := by
    rw [hRoot]
    exact (Subgroup.zpowers δ).pow_mem (Subgroup.mem_zpowers δ) m
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp ((Subgroup.zpowers_le.mpr hpδ) hmem)
  have hSigned := signed_inFrame_zpow_in_cusp_frame P (δ : SL(2, ℝ)) q hq hForm n
  rw [← Subgroup.coe_zpow, hn] at hSigned
  have htr : Matrix.trace (inFrame P (γ : SL(2, ℝ))).val =
      Matrix.trace (γ : SL(2, ℝ)).val := by
    simpa only [inFrame,inv_inv] using trace_conjugate (γ : SL(2, ℝ)) P⁻¹
  rw [←htr]
  rcases hSigned with he | he <;> rw [he] <;> norm_num [unipotent,Matrix.trace_fin_two]

/-- The original finite-area proper cusp cylinder cannot contain a closed
geodesic. Its actual cyclic covering supplies the exclusion, including
for paths on the closed cuff of the cusp neighborhood. -/
private theorem no_axis_in_finite_area_cusp (f : ClosedLoop (OrbitSurface Γ))
    (E : CuspEndBoundedBy f) (hFin : OrbitSurface.area Γ (range E.map) ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (h : ∀ t, OrbitSurface.projection Γ (hyperbolicAxis γ hγ t) ∈ range E.map) : False := by
  let U := range E.map
  let x := hyperbolicAxis γ hγ 0
  let H := componentGroup Γ U x
  let S := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ U x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ U x)
  let e : (LoopCircle × Ici (0 : ℝ)) ≃ₜ U := E.closedEmbedding.isEmbedding.toHomeomorph
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace (Ici (0 : ℝ)) := (convex_Ici (0 : ℝ)).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := e.locallyPathConnectedSpace
  obtain ⟨g,hGen⟩ := connected_stabilizer_eq_zpowers_of_boundary_cylinder Γ U e x (h 0)
  have hMem := axis_deck_mem_region Γ U γ hγ h
  rw [subregionDeckGroup_eq_connected_stabilizer,hGen] at hMem
  have hH : H = Subgroup.zpowers (g : SL(2, ℝ)) := by
    change (MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)).map
      Γ.subtype = _
    rw [hGen, MonoidHom.map_zpowers]
    rfl
  obtain ⟨hClosed,hNoncompact,hFront,hArea⟩ := proper_cylinder_component_geometry Γ f E x (h 0)
  have hTrace : |Matrix.trace (g : SL(2, ℝ)).val| = 2 := by
    refine le_antisymm (le_of_not_gt ?_) (FreeLoops.abs_trace_ge_two Γ g)
    intro hHyp
    exact hFin (hArea.symm.trans (hyperbolic_cyclic_noncompact_region_area_top
      (g : SL(2, ℝ)) hHyp H hH (A := S) hClosed hFront hNoncompact))
  have hg : g ≠ 1 := by
    intro he
    rw [he,Subgroup.zpowers_one_eq_bot] at hMem
    exact hyperbolic_smul_ne γ hγ UpperHalfPlane.I
      (by simp [Subgroup.mem_bot.mp hMem])
  exact (not_lt_of_ge (trace_parabolic_power Γ g γ hg hTrace hMem).le) hγ

/-- No positive-period closed geodesic, including a repeated one, lies in
an actual disk. -/
theorem no_periodic_geodesic_in_disk (U : Set (OrbitSurface Γ)) [ContractibleSpace U]
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (hp : Function.Periodic (OrbitSurface.projection Γ ∘ a) P)
    (h : OrbitSurface.projection Γ '' range a ⊆ U) : False := by
  obtain ⟨g,hg,hRange,_⟩ := periodic_line_eq_hyperbolic_axis Γ a ha P hP hp
  rw [hRange] at h
  exact no_axis_in_contractible_disk Γ U g hg (fun t => h ⟨_,mem_range_self t,rfl⟩)

/-- A closed geodesic cannot stay in or on the cuff of an original proper
cusp neighborhood of finite physical area. -/
theorem no_periodic_geodesic_in_cusp (f : ClosedLoop (OrbitSurface Γ))
    (E : CuspEndBoundedBy f) (hFin : OrbitSurface.area Γ (range E.map) ≠ ⊤)
    (a : ℝ → ℍ) (ha : Isometry a) (P : ℝ) (hP : 0 < P)
    (hp : Function.Periodic (OrbitSurface.projection Γ ∘ a) P)
    (h : OrbitSurface.projection Γ '' range a ⊆ range E.map) : False := by
  obtain ⟨g,hg,hRange,_⟩ := periodic_line_eq_hyperbolic_axis Γ a ha P hP hp
  rw [hRange] at h
  exact no_axis_in_finite_area_cusp Γ f E hFin g hg (fun t => h ⟨_,mem_range_self t,rfl⟩)

/-- Two primitive closed geodesics carried by one actual annulus are the
same unoriented geodesic. In particular any contained geodesic core is unique. -/
theorem primitive_class_eq_in_annulus {T : Type*} [TopologicalSpace T]
    [ContractibleSpace T] [LocallyPathConnectedSpace T] (U : Set (OrbitSurface Γ))
    (e : (LoopCircle × T) ≃ₜ U) (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : ∀ t, OrbitSurface.projection Γ (u.axis t) ∈ U)
    (hv : ∀ t, OrbitSurface.projection Γ (v.axis t) ∈ U) :
    Classes.classOf Γ u = Classes.classOf Γ v := by
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : PathConnectedSpace LoopCircle :=
    (show Function.Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace
      continuous_quot_mk
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : PathConnectedSpace U := e.pathConnectedSpace
  let : LocallyPathConnectedSpace U := e.locallyPathConnectedSpace
  let H (x : ℍ) := MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)
  let a := (deckEquiv Γ).symm u.deck
  let b := (deckEquiv Γ).symm v.deck
  have hA : a ∈ H (u.axis 0) := primitive_axis_deck_mem_connected_stabilizer Γ U u hu
  have hB : b ∈ H (v.axis 0) := primitive_axis_deck_mem_connected_stabilizer Γ U v hv
  obtain ⟨g,hg⟩ := connected_stabilizer_eq_zpowers_of_cylinder Γ U e (u.axis 0) (hu 0)
  let : IsCyclic (H (u.axis 0)) :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq_top (H (u.axis 0))).mpr ⟨g,hg.symm⟩
  have hCyclic : H (u.axis 0) = Subgroup.zpowers a :=
    (cyclic_subgroup_containing_axis_eq_zpowers Γ (H (u.axis 0)) u hA).1
  obtain ⟨c,_hc,hConj⟩ := subregion_stabilizer_deck_conjugacy Γ U
    (u.axis 0) (v.axis 0) (hu 0) (hv 0)
  change H (v.axis 0) = (H (u.axis 0)).map (MulAut.conj c).toMonoidHom at hConj
  rw [hCyclic,MonoidHom.map_zpowers] at hConj
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hConj ▸ hB)
  change ((MulAut.conj c) a) ^ n = b at hn
  have hDeck : deckEquiv Γ b = v.deck := (deckEquiv Γ).apply_symm_apply _
  have hHyper := representedAxis_hyperbolic Γ v b hDeck.symm
  have hb0 : b ≠ 1 := fun he => hyperbolic_smul_ne b hHyper UpperHalfPlane.I (by simp [he])
  have hbP : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ b := by
    intro η m hm he
    apply v.primitive (deckEquiv Γ η) m hm
    rw [←map_pow,he,hDeck]
  apply (Classes.class_eq_iff Γ u v).mpr
  refine ⟨deckEquiv Γ c,?_⟩
  rcases primitive_zpow_exponent ((MulAut.conj c) a) b hb0 hbP n hn.symm with he | he
  · left
    rw [he,zpow_one] at hn
    rw [←hDeck,←hn]
    simp only [MulAut.conj_apply, map_mul, map_inv, a, MulEquiv.apply_symm_apply]
  · right
    rw [he,zpow_neg_one] at hn
    rw [←hDeck,←hn]
    simp only [MulAut.conj_apply, map_mul, map_inv, a, MulEquiv.apply_symm_apply]
    group

/-- A genuine metric geodesic segment lies on the isometric line
containing its endpoints, with the parameter in the original interval. -/
theorem isometric_line_contains_metric_segment (a : ℝ → ℍ) (ha : Isometry a)
    (s t : ℝ) (z : ℍ)
    (hz : dist (a s) z + dist z (a t) = dist (a s) (a t)) :
    z ∈ a '' uIcc s t := by
  obtain ⟨S,hs,ht⟩ := WP.Geometry.HyperbolicGaussBonnet.canonical_exists_pair_vertical (a s) (a t)
  let v (r : ℝ) := S • a r
  have hv : Isometry v := (isometry_smul ℍ S).comp ha
  have hZ : dist (v s) (S • z) + dist (S • z) (v t) = dist (v s) (v t) := by
    simpa only [v,(isometry_smul ℍ S).dist_eq] using hz
  obtain ⟨hz0,hzb⟩ := FiniteCut.vertical_metric_between (v s) (v t) (S • z) hs ht hZ
  let q (r : ℝ) := Real.log (v r).im
  have hq : Continuous q :=
    (UpperHalfPlane.continuous_im.comp hv.continuous).log (fun r => (v r).im_ne_zero)
  obtain ⟨r,hr,he⟩ := intermediate_value_uIcc hq.continuousOn hzb
  have hbt : Wbtw ℝ s r t := mem_segment_iff_wbtw.mp (by simpa only [segment_eq_uIcc] using hr)
  have hr0 : (v r).re = 0 := (FiniteCut.vertical_metric_between (v s) (v t) (v r) hs ht
    (by simpa only [hv.dist_eq] using (dist_add_dist_eq_iff.mpr hbt))).1
  refine ⟨r,hr,?_⟩
  apply (isometry_smul ℍ S).injective
  apply UpperHalfPlane.ext_re_im
  · exact hr0.trans hz0.symm
  · exact Real.log_injOn_pos (v r).im_pos (S • z).im_pos he

/-- The original T.1 seam-axis instance on the same physical line. -/
theorem axis_contains_metric_segment (g : SL(2, ℝ))
    (hg : 2 < |Matrix.trace g.val|) (s t : ℝ) (z : ℍ)
    (hz : dist (hyperbolicAxis g hg s) z + dist z (hyperbolicAxis g hg t) =
      dist (hyperbolicAxis g hg s) (hyperbolicAxis g hg t)) :
    z ∈ hyperbolicAxis g hg '' uIcc s t :=
  isometric_line_contains_metric_segment _ (isometry_hyperbolicAxis g hg) s t z hz

end WP.V5.Stage1.OriginalGeodesics
