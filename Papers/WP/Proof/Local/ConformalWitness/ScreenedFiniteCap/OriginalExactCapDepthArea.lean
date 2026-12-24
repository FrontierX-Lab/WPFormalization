import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDeepCuspReadout
import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement

/-! The unit-cusp deletion on the actual cap has an exact area, including
the original area-preserving identification with its ambient finite surface. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.WordGraphBorel WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.LiteralCutTransplant WP.V5.ActualCutFibre
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

set_option maxHeartbeats 0 in
-- The actual cusp pieces are reindexed by the source labels and their exact Jacobian.
open scoped Classical in
/-- The physical intrinsic depth tail has one disjoint unit-width strip
per actual cusp. This holds for every nonnegative printed depth. -/
theorem actual_native_unit_depth_tail_area (H : SurfaceGroup) (l : SL2Lift (Deck H))
    {k : ℕ} (β : Fin k ≃ ParabolicCuspClass l.group) (t : ℝ) (ht : 0 ≤ t) :
    area H (projection H '' {z | groupDeepCusp H z t}) =
      ENNReal.ofReal ((k : ℝ) * Real.exp (-t)) := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck H) l
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck H) l
  obtain ⟨g, F, hClass, hFrame, hOcc⟩ := groupDeepCusp_iff_standard_horoballs H l
  let E (i : Fin k) := (fun z : ℍ => F (β i) • z) '' horoballStrip 1 (Real.exp t)
  let C (i : Fin k) := SLπ l.group '' E i
  have hStrip (i : Fin k) : E i ⊆ (fun z : ℍ => F (β i) • z) '' horoballStrip 1 1 := by
    apply image_mono
    intro z hz
    exact ⟨hz.1,
      (by simpa only [Real.exp_zero] using Real.exp_monotone ht : 1 ≤ Real.exp t).trans_lt hz.2⟩
  have hInj (i : Fin k) : InjOn (SLπ l.group) (E i) :=
    (actual_unit_cusp_period_injective l.group (F (β i)) (g (β i)).val
      (g (β i)).property (hFrame (β i))).mono (hStrip i)
  have hE (i : Fin k) : MeasurableSet (E i) :=
    (Homeomorph.smul (F (β i)) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_horoballStrip _ _)
  have hC (i : Fin k) : MeasurableSet (C i) :=
    (hE i).image_of_continuousOn_injOn
      (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection l.group).continuousOn (hInj i)
  have hDis : Pairwise (fun i i' => Disjoint (C i) (C i')) := by
    intro i i' hii
    have hDistinct : ¬ ∃ a : l.group,
        (g (β i')).val = a * (g (β i)).val * a⁻¹ ∨ (g (β i')).val = a * (g (β i)).val⁻¹ * a⁻¹ := by
      intro ha
      have he := (parabolicCuspClass_eq_iff l.group (g (β i)) (g (β i'))).mpr ha
      rw [hClass (β i), hClass (β i')] at he
      exact hii (β.injective he)
    exact (actual_distinct_unit_cusp_disjoint l.group (F (β i)) (F (β i')) _ _
      (g (β i)).property (g (β i')).property (hFrame (β i)) (hFrame (β i')) hDistinct).mono
      (image_mono (hStrip i)) (image_mono (hStrip i'))
  have hSame : SLπ l.group '' {z | groupDeepCusp H z t} = ⋃ i, C i := by
    ext q
    obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
    constructor
    · rintro ⟨x, hx, hq⟩
      obtain ⟨c, hc⟩ := mem_iUnion.mp ((hOcc x t).mp hx)
      exact mem_iUnion.mpr ⟨β.symm c, by simpa only [C, E, Equiv.apply_symm_apply, ← hq] using hc⟩
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact ⟨z,(hOcc z t).mpr (mem_iUnion.mpr ⟨β i, hi⟩), rfl⟩
  let f := liftForward H l
  have hMap : projection H '' {z | groupDeepCusp H z t} = f '' (⋃ i, C i) := by
    rw [← hSame, image_image]
    rfl
  have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving H l
  have hEmb : MeasurableEmbedding f := (liftHomeomorph H l).toMeasurableEquiv.measurableEmbedding
  rw [hMap, ← hMP.map_eq, hEmb.map_apply, (liftForward_bijective H l).injective.preimage_image,
    measure_iUnion hDis hC]
  have hArea (i : Fin k) : SLarea l.group (C i) = ENNReal.ofReal (Real.exp (-t)) := by
    rw [show C i = SLπ l.group '' E i from rfl,
      WP.Geometry.HyperbolicModel.OrbitSurface.area_image l.group (hE i) (hInj i)]
    change volume ((Matrix.SpecialLinearGroup.mapGL ℝ (F (β i))) • horoballStrip 1 (Real.exp t)) = _
    rw [measure_smul, volume_horoballStrip _ _ (Real.exp_pos t), Real.exp_neg, one_div]
  simp only [hArea, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]

set_option maxHeartbeats 0 in
-- The two cusp depth conditions are transported through the original deck lift.
open scoped Classical in
/-- The entire intrinsic deep cusp event already lies on the open side
of the actual simple waist, including all its ambient representatives
chosen in that same side. -/
theorem groupDeepCusp_subset_actual_open_waist (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (hS : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (t : ℝ) (ht : 0 ≤ t) :
    {z | groupDeepCusp (waistSideGroup p) z t} ⊆ waistLiftSide p := by
  let H := waistSideGroup p
  let lH := waistSideInheritedLift p l
  obtain ⟨g, F, _, hFrame, hOcc⟩ := groupDeepCusp_iff_standard_horoballs H lH
  intro z hz
  obtain ⟨c, y, ⟨w, hw, rfl⟩, hQ⟩ := mem_iUnion.mp ((hOcc z t).mp hz)
  have hHoroball : F c • w ∈ framedOpenHoroball (F c) t := by
    change t < (cuspCoordinates (F c) (F c • w)).2
    change t < Real.log (((F c)⁻¹ • (F c • w)) : ℍ).im
    rw [inv_smul_smul]
    exact (Real.lt_log_iff_exp_lt w.im_pos).mpr hw.2
  have hInside := closed_standard_cusp_subset_waistLiftSide p l hS (g c).val (F c) t ht (hFrame c)
    (subset_closure hHoroball)
  obtain ⟨a, ha⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff lH.group _ _).mp hQ
  have hAction := CoherentLift.lift_action (Deck H) lH a (F c • w)
  let b := lH.equivalence a
  obtain ⟨d, hd, he⟩ : (b : PSL2) ∈ waistSideStabilizer p := b.property
  change d • waistLiftSide p = waistLiftSide p at hd
  change (a : SL(2, ℝ)) • (F c • w) = z at ha
  have hz' : (b : PSL2) • (F c • w) = z := hAction.trans ha
  rw [← hz', ← he, ← hd]
  exact ⟨F c • w, hInside, rfl⟩

open scoped Classical in
private theorem groupDeepCusp_deck_invariant (H : SurfaceGroup) (l : SL2Lift (Deck H))
    (a : Deck H) (z : ℍ) (t : ℝ) :
    groupDeepCusp H ((a : PSL2) • z) t ↔ groupDeepCusp H z t := by
  obtain ⟨_, _, _, _, hOcc⟩ := groupDeepCusp_iff_standard_horoballs H l
  let b := l.equivalence.symm a
  have hAct : (a : PSL2) • z = (b : SL(2, ℝ)) • z := by
    have h := CoherentLift.lift_action (Deck H) l b z
    rw [show l.equivalence b = a from l.equivalence.apply_symm_apply a] at h
    exact h
  have hMap : SLπ l.group ((b : SL(2, ℝ)) • z) = SLπ l.group z :=
    WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul l.group b z
  rw [hOcc, hOcc z t, hAct, hMap]

open scoped Classical in
private theorem measurableSet_intrinsic_deep_cusp (H : SurfaceGroup) (t : ℝ) :
    MeasurableSet {z | groupDeepCusp H z t} :=
  measurableSet_groupDeepCusp.preimage
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)

set_option maxHeartbeats 0 in
-- The lift and projection produce the same measurable waist subfibre.
open scoped Classical in
private theorem area_native_waist_subfibre_eq_dirichlet (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (U : Set ℍ) (hU : MeasurableSet U)
    (hInside : U ⊆ waistLiftSide p)
    (hInv : ∀ (a : Deck (waistSideGroup p)) ⦃x⦄, x ∈ U → (a : PSL2) • x ∈ U) :
    area p.val.1.1 (projection p.val.1.1 '' U) =
      (volume : Measure ℍ) (U ∩ dirichletDomain (waistSideGroup p)) := by
  let H := waistSideGroup p
  have hImage : projection H '' (U ∩ dirichletDomain H) = projection H '' U := by
    refine Subset.antisymm (image_mono inter_subset_left) ?_
    rintro q ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hProj⟩ := exists_mem_nativeDirichletDomain H x
    obtain ⟨a, ha⟩ := (projection_eq_iff H x y).mp hProj.symm
    exact ⟨y,⟨ha ▸ hInv a hx, hy⟩, hProj⟩
  rw [area_native_waist_subfibre_eq p l U hU hInside hInv, ← hImage]
  exact native_area_image H (hU.inter (measurable_dirichletDomain H))
    (fun _ hx _ hy he => dirichletDomain_injOn H hx.2 hy.2 he)

set_option maxHeartbeats 0 in
-- The depth area uses the original cut projection and the labelled cusp sum.
open scoped Classical in
/-- The original open cap loses exactly the total of the unit cusp tails.
Both sides refer to the same points and same ambient area used in (X.1). -/
theorem actual_original_waist_depth_area_eq (p : WaistSideRoot)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lK : SL2Lift (Deck (waistSideGroup p)))
    (hS : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    {k : ℕ} (β : Fin k ≃ ParabolicCuspClass lK.group)
    (t : ℝ) (ht : 0 ≤ t) :
    area p.val.1.1 (projection p.val.1.1 ''
      {z ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) z t}) =
      ENNReal.ofReal ((k : ℝ) * Real.exp (-t)) := by
  let H := waistSideGroup p
  let U : Set ℍ := {z | groupDeepCusp H z t}
  have hInside : U ⊆ waistLiftSide p := groupDeepCusp_subset_actual_open_waist p lΓ hS t ht
  have hEq : {z ∈ waistLiftSide p | groupDeepCusp H z t} = U := by
    ext z
    exact ⟨fun h => h.2, fun h => ⟨hInside h, h⟩⟩
  have hMeas : MeasurableSet U := measurableSet_intrinsic_deep_cusp H t
  have hInv (a : Deck H) ⦃z⦄ (hz : z ∈ U) : (a : PSL2) • z ∈ U :=
    (groupDeepCusp_deck_invariant H lK a z t).mpr hz
  rw [hEq, area_native_waist_subfibre_eq p lΓ U hMeas hInside hInv]
  exact actual_native_unit_depth_tail_area H lK β t ht

set_option maxHeartbeats 0 in
-- The retained area uses both measurable sides of the original cut.
open scoped Classical in
/-- The exact retained physical area of the original open cap. The
truncation removes precisely the rooted depth event used by the screen. -/
theorem actual_original_waist_retained_area_eq (p : WaistSideRoot)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lK : SL2Lift (Deck (waistSideGroup p)))
    (hS : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    {k : ℕ} (β : Fin k ≃ ParabolicCuspClass lK.group)
    (t : ℝ) (ht : 0 ≤ t) :
    area p.val.1.1 (projection p.val.1.1 ''
      {z ∈ waistLiftSide p | ¬groupDeepCusp (waistSideGroup p) z t}) =
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 - ENNReal.ofReal ((k : ℝ) * Real.exp (-t)) := by
  let H := waistSideGroup p
  let W := waistLiftSide p
  let U : Set ℍ := {z | groupDeepCusp H z t}
  let F := dirichletDomain H
  have hInside : U ⊆ W := groupDeepCusp_subset_actual_open_waist p lΓ hS t ht
  have hD := measurableSet_intrinsic_deep_cusp H t
  have hF := measurable_dirichletDomain H
  have hAct (a : Deck H) ⦃z⦄ (hz : z ∈ W) : (a : PSL2) • z ∈ W := by
    obtain ⟨b, hb, he⟩ : (a : PSL2) ∈ waistSideStabilizer p := a.property
    change b • W = W at hb
    rw [← he, ← hb]
    exact ⟨z, hz, rfl⟩
  have hInv (a : Deck H) ⦃z⦄ (hz : z ∈ W \ U) : (a : PSL2) • z ∈ W \ U :=
    ⟨hAct a hz.1, fun h => hz.2 ((groupDeepCusp_deck_invariant H lK a z t).mp h)⟩
  have hExact : (volume : Measure ℍ) (U ∩ F) = ENNReal.ofReal ((k : ℝ) * Real.exp (-t)) := by
    rw [← area_native_waist_subfibre_eq_dirichlet p lΓ U hD hInside
      (fun a z hz => (groupDeepCusp_deck_invariant H lK a z t).mpr hz)]
    have hFibre : {z ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) z t} = U := by
      ext z
      exact ⟨fun h => h.2, fun h => ⟨hInside h, h⟩⟩
    rw [← hFibre]
    exact actual_original_waist_depth_area_eq p lΓ lK hS β t ht
  change area p.val.1.1 (projection p.val.1.1 '' (W \ U)) = _
  rw [area_native_waist_subfibre_eq_dirichlet p lΓ _ ((measurableSet_waistLiftSide p).diff hD)
    sdiff_subset hInv, waistOpenSideArea_eq_own_stabilizer_transversal p lΓ, ← hExact]
  have hCut : (W \ U) ∩ F = (W ∩ F) \ (U ∩ F) := by
    ext z
    constructor
    · rintro ⟨⟨hw, hu⟩, hf⟩
      exact ⟨⟨hw, hf⟩, fun h => hu h.1⟩
    · rintro ⟨⟨hw, hf⟩, hu⟩
      exact ⟨⟨hw, fun h => hu ⟨h, hf⟩⟩, hf⟩
  rw [hCut, measure_sdiff (inter_subset_inter_left F hInside) (hD.inter hF).nullMeasurableSet
    (hExact.trans_ne ENNReal.ofReal_ne_top)]

set_option maxHeartbeats 0 in
-- The exact cut labels and Euler count are transported together.
open scoped Classical in
/-- The given actual cap has its complete cusp catalogue on its same
native side lift, with every original cusp class counted once. -/
theorem actual_original_planar_cap_cusp_labels (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hS : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hFinite : SLarea l.group univ ≠ ⊤)
    (j : ℕ)
    (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal
      (2 * Real.pi * ((j : ℝ) + 1)))
    (hCusps : hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (j + 3)) :
    ∃ lK : SL2Lift (Deck (waistSideGroup p)),
      Nonempty (Fin (j + 2) ≃ ParabolicCuspClass lK.group) := by
  let Γ := p.val.1.1
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let K := cutSurface Γ l F z
  let lK := cutLift Γ l F z
  let a := rootedOriginalPrimitive p hp
  have hK : K = waistSideGroup p := by
    change cutSurface Γ l {nativeAxialClass Γ l a} z = _
    exact actual_singleton_cutSurface_eq_waistSide p l _ (nativeAxialClass_trace Γ l a)
  have hLift : lK.group = pieceGroup l.group F z := cutLift_group Γ l F z
  let : Finite (ParabolicCuspClass lK.group) := hLift.symm ▸
    finite_finiteCutCuspClasses l.group F z (rootedOriginalCut_mem_open p l hp) hFinite
  have hCard : Nat.card (ParabolicCuspClass (pieceGroup l.group F z)) = j + 2 :=
    (rootedOriginalCut_planar_of_area_and_cusps p l hp hS hFinite j hArea hCusps).2.1
  have hCardK : Nat.card (ParabolicCuspClass lK.group) = j + 2 := hLift.symm ▸ hCard
  let lSide : SL2Lift (Deck (waistSideGroup p)) := hK ▸ lK
  have hTransport {H₁ H₂ : SurfaceGroup} (h : H₁ = H₂) (l₁ : SL2Lift (Deck H₁)) :
      (h ▸ l₁ : SL2Lift (Deck H₂)).group = l₁.group := by
    cases h
    rfl
  have hSide : lSide.group = lK.group := hTransport hK lK
  let β : Fin (j + 2) ≃ ParabolicCuspClass lSide.group :=
    hSide.symm ▸ (Finite.equivFinOfCardEq hCardK).symm
  exact ⟨lSide,⟨β⟩⟩

set_option maxHeartbeats 0 in
-- The original cap area is identified with the two complementary depth regions.
open scoped Classical in
/-- For the actual rooted cap selected in (X.1), the physical area of the
kept portion is the exact quantity used in the marked intensity. -/
theorem actual_original_planar_cap_retained_area_eq (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hS : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hFinite : SLarea l.group univ ≠ ⊤)
    (j : ℕ)
    (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal
      (2 * Real.pi * ((j : ℝ) + 1)))
    (hCusps : hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (j + 3))
    (t : ℝ) (ht : 0 ≤ t) :
    area p.val.1.1 (projection p.val.1.1 ''
      {z ∈ waistLiftSide p | ¬groupDeepCusp (waistSideGroup p) z t}) =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) -
        ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t)) := by
  obtain ⟨lSide,⟨β⟩⟩ :=
    actual_original_planar_cap_cusp_labels p l hp hS hFinite j hArea hCusps
  rw [actual_original_waist_retained_area_eq p l lSide hS β t ht, hArea]
  push_cast
  rfl

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
