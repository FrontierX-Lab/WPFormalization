import Papers.WP.Proof.Geometry.ActualUnitCuspDisplacement
import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedLocal
import Papers.WP.Proof.Geometry.ActualParabolicGeodesicLoop

/-! The actual depth-one swath is characterized by the nearest-core
projection. This supplies the physical sets for the projected area readout. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification HyperbolicMargulis

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
/-- A point of the actual depth-`depth` swath has its unique nearest foot in
the retained core and at distance at most `depth`. Conversely these data
read the whole swath using the ambient metric. -/
theorem mem_unitSwathPreimageAt_iff (depth : ℝ) (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (hVert : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ)
    (B : Set (OrbitSurface Γ)) (x : OrbitSurface Γ) :
    x ∈ unitSwathPreimageAt Γ depth P B ↔ x ∉ range T ∧ dist x (T x) ≤ depth ∧ T x ∈ B := by
  let C (c : ParabolicCuspClass Γ) := OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
  have hDist (c : ParabolicCuspClass Γ) (z : ℍ) (hz : z ∈ horoballStrip 1 1) :
      dist (OrbitSurface.projection Γ (P c • z)) (T (OrbitSurface.projection Γ (P c • z))) = Real.log z.im := by
    have hT := mem_range_self (f := T) (OrbitSurface.projection Γ (P c • z))
    rw [hRange,hVert c z hz] at hT
    rw [hVert c z hz]
    exact actual_unit_cusp_dist_eq_log_height Γ (P c) (g c).val (hFrame c) z hz.2
      (fun hm => hT (mem_iUnion.mpr ⟨c,hm⟩))
  constructor
  · intro h
    obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp h
    refine ⟨?_,?_,?_⟩
    · rw [hRange]
      exact fun h => h (mem_iUnion.mpr ⟨c,_,⟨z,hz.2.1,rfl⟩,rfl⟩)
    · rw [hDist c z hz.2.1,Real.log_le_iff_le_exp z.im_pos]
      exact le_of_not_gt (fun hh => hz.2.2 ⟨hz.2.1.1,hh⟩)
    · rw [hVert c z hz.2.1]
      exact hz.1
  · rintro ⟨hx,hDepth,hB⟩
    have hx' : x ∈ ⋃ c, C c := by
      rw [hRange] at hx
      exact not_not.mp hx
    obtain ⟨c,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp hx'
    refine mem_iUnion.mpr ⟨c,_,⟨z,⟨?_,hz,?_⟩,rfl⟩,rfl⟩
    · rw [hVert c z hz] at hB
      exact hB
    · intro he
      rw [hDist c z hz,Real.log_le_iff_le_exp z.im_pos] at hDepth
      exact he.2.not_ge hDepth

omit [IsCancelSMul Γ ℍ] in
/-- A point of the actual depth-one swath has its unique nearest foot in
the retained core and at distance at most one. Conversely these data
read the whole swath using the ambient metric. -/
theorem mem_unitSwathPreimage_iff (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (hVert : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ)
    (B : Set (OrbitSurface Γ)) (x : OrbitSurface Γ) :
    x ∈ unitSwathPreimage Γ P B ↔ x ∉ range T ∧ dist x (T x) ≤ 1 ∧ T x ∈ B := by
  simpa only [unitSwathPreimage] using
    mem_unitSwathPreimageAt_iff Γ 1 g P T hFrame hVert hRange B x

end WP.Geometry.HyperbolicCusps

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis

variable (Γ Δ : Subgroup SL(2,ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The exact unit-cusp core test at a point of the ambient ball,
expressed on the physical closed-ball carrier. -/
theorem actual_unit_cusp_core_read_ambient {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (a : AmbientBall Γ (OrbitSurface.projection Γ o) r)
    (ha : dist a.val (OrbitSurface.projection Γ o) + unitCuspCut < r) :
    (∀ c : ParabolicCuspClass Γ, a.val ∉ cuspClassRegionAt Γ unitCuspCut c) ↔
      ∀ c : ParabolicCuspClass Δ, (F a).val ∉ cuspClassRegionAt Δ unitCuspCut c := by
  have ha' : a.val ∈ ball (OrbitSurface.projection Γ o) (r - unitCuspCut) :=
    mem_ball.mpr (by linarith)
  rw [← OrbitSurface.image_ball_projection] at ha'
  obtain ⟨z,hz,he⟩ := ha'
  let x : ball o r := ⟨z,mem_ball.mpr (by linarith [mem_ball.mp hz,unitCuspCut_pos])⟩
  have hx : dist x.val o + unitCuspCut < r := by
    change dist z o + unitCuspCut < r
    linarith [mem_ball.mp hz]
  have hEq : upstairsBallProjection Γ x = a := Subtype.ext he
  simpa only [quotientBallRead,hEq,show OrbitSurface.projection Γ x.val = a.val from he] using
    actual_unit_cusp_core_read_from_old_ball Γ Δ hr F hF x hx

open Filter in
open scoped _root_.Topology in
/-- The same local comparison identifies the frontier of the actual
retained closed core, including the equality case of the cusp cutoff. -/
theorem actual_unit_cusp_frontier_read_ambient {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (a : AmbientBall Γ (OrbitSurface.projection Γ o) r)
    (ha : dist a.val (OrbitSurface.projection Γ o) + unitCuspCut < r) :
    a.val ∈ frontier {x | ∀ c : ParabolicCuspClass Γ, x ∉ cuspClassRegionAt Γ unitCuspCut c} ↔
      (F a).val ∈ frontier {x | ∀ c : ParabolicCuspClass Δ, x ∉ cuspClassRegionAt Δ unitCuspCut c} := by
  let o₀ := OrbitSurface.projection Γ o
  let p₀ := OrbitSurface.projection Δ p
  let X := AmbientBall Γ o₀ r
  let Y := AmbientBall Δ p₀ r
  let U : Set (OrbitSurface Γ) := {x | ∀ c : ParabolicCuspClass Γ, x ∉ cuspClassRegionAt Γ unitCuspCut c}
  let V : Set (OrbitSurface Δ) := {x | ∀ c : ParabolicCuspClass Δ, x ∉ cuspClassRegionAt Δ unitCuspCut c}
  have hdist : dist (F a).val p₀ = dist a.val o₀ := by
    change dist (F a) (ambientBallRoot Δ p₀ r hr.le) = dist a (ambientBallRoot Γ o₀ r hr.le)
    rw [← hF, F.dist_eq]
  have ha₀ : dist a.val o₀ < r := by linarith [unitCuspCut_pos]
  have hp₀ : dist (F a).val p₀ < r := hdist.trans_lt ha₀
  have hmapA : Filter.map (Subtype.val : X → OrbitSurface Γ) (𝓝 a) = 𝓝 a.val := by
    rw [map_nhds_subtype_val]
    exact nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr ha₀))
      ball_subset_closedBall)
  have hmapB : Filter.map (Subtype.val : Y → OrbitSurface Δ) (𝓝 (F a)) = 𝓝 (F a).val := by
    rw [map_nhds_subtype_val]
    exact nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hp₀))
      ball_subset_closedBall)
  have hmapF : Filter.map F (𝓝 a) = 𝓝 (F a) := F.toHomeomorph.map_nhds_eq a
  have hnear : {x : X | dist x.val o₀ + unitCuspCut < r} ∈ 𝓝 a :=
    (isOpen_lt ((continuous_subtype_val.dist continuous_const).add continuous_const)
      continuous_const).mem_nhds ha
  have hmatch : ∀ᶠ x in 𝓝 a, x.val ∈ U ↔ (F x).val ∈ V :=
    Filter.Eventually.mono hnear (fun x hx => actual_unit_cusp_core_read_ambient Γ Δ hr F hF x hx)
  change a.val ∈ frontier U ↔ (F a).val ∈ frontier V
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently]
  rw [← hmapA, ← hmapB, ← hmapF]
  simp only [Filter.frequently_map, mem_compl_iff]
  exact and_congr (Filter.frequently_congr hmatch)
    (Filter.frequently_congr (hmatch.mono (fun _ h => not_congr h)))

/-- The finite observation transports the unique nearest-core foot
whenever the original point lies `depth` from its retained foot. Twice
that depth covers the candidate minimizers on each side. -/
theorem observed_nearest_core_projection_at_depth
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {R r depth : ℝ} (hR : 0 ≤ R) (hdepth : 0 ≤ depth) (hr : R+2*depth ≤ r)
    (F : closedBall o r ≃ᵢ closedBall p r)
    (hF : F ⟨o,mem_closedBall_self (by linarith : 0 ≤ r)⟩ =
      ⟨p,mem_closedBall_self (by linarith : 0 ≤ r)⟩)
    (T : X → X) (U : Y → Y)
    (hCore : ∀ z : closedBall o r, dist z.val o ≤ R+2*depth → (z.val ∈ range T ↔ (F z).val ∈ range U))
    (hNearT : ∀ x y, y ∈ range T → dist x (T x) ≤ dist x y)
    (hNearU : ∀ x y, y ∈ range U → dist x (U x) ≤ dist x y ∧ (dist x y = dist x (U x) → y = U x))
    (x : closedBall o r) (hx : dist x.val o ≤ R+depth) (ht : dist (T x.val) o ≤ R)
    (hDepth : dist x.val (T x.val) ≤ depth) :
    ∃ t : closedBall o r, t.val = T x.val ∧ (F t).val = U (F x).val := by
  have hRoot (z : closedBall o r) : dist (F z).val p = dist z.val o := by
    change dist (F z) (⟨p,mem_closedBall_self (by linarith : 0 ≤ r)⟩ : closedBall p r) =
      dist z (⟨o,mem_closedBall_self (by linarith : 0 ≤ r)⟩ : closedBall o r)
    rw [← hF,F.dist_eq]
  let t : closedBall o r := ⟨T x.val,mem_closedBall.mpr (by linarith)⟩
  have htCore : (F t).val ∈ range U :=
    (hCore t (by change dist (T x.val) o ≤ _; linarith)).mp (mem_range_self _)
  have hLeg : dist (F x).val (F t).val = dist x.val (T x.val) := F.dist_eq x t
  have hShort := (hNearU (F x).val (F t).val htCore).1
  have hUrad : dist (U (F x).val) p ≤ R+2*depth := calc
    _ ≤ dist (U (F x).val) (F x).val + dist (F x).val p := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm (U (F x).val),hRoot x]; linarith
  let u : closedBall p r := ⟨U (F x).val,mem_closedBall.mpr (hUrad.trans hr)⟩
  let s := F.symm u
  have hFs : F s = u := F.apply_symm_apply u
  have hsRad : dist s.val o ≤ R+2*depth := by rw [← hRoot s,hFs]; exact hUrad
  have hsCore : s.val ∈ range T := (hCore s hsRad).mpr (by rw [hFs]; exact mem_range_self _)
  have hsDist : dist x.val s.val = dist (F x).val (U (F x).val) := by
    change dist x s = dist (F x) u
    rw [←hFs,F.dist_eq]
  have hMinimum := (hNearT x.val s.val hsCore).trans_eq hsDist
  have hEq : dist (F x).val (F t).val = dist (F x).val (U (F x).val) :=
    le_antisymm (hLeg.trans_le hMinimum) hShort
  exact ⟨t,rfl,(hNearU (F x).val (F t).val htCore).2 hEq⟩

/-- The finite observation transports the unique nearest-core foot
whenever the original point lies one unit from its retained foot. Two
units of margin cover the candidate minimizers on each side. -/
theorem observed_nearest_core_projection
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {R r : ℝ} (hR : 0 ≤ R) (hr : R+2 ≤ r)
    (F : closedBall o r ≃ᵢ closedBall p r)
    (hF : F ⟨o,mem_closedBall_self (by linarith : 0 ≤ r)⟩ =
      ⟨p,mem_closedBall_self (by linarith : 0 ≤ r)⟩)
    (T : X → X) (U : Y → Y)
    (hCore : ∀ z : closedBall o r, dist z.val o ≤ R+2 → (z.val ∈ range T ↔ (F z).val ∈ range U))
    (hNearT : ∀ x y, y ∈ range T → dist x (T x) ≤ dist x y)
    (hNearU : ∀ x y, y ∈ range U → dist x (U x) ≤ dist x y ∧ (dist x y = dist x (U x) → y = U x))
    (x : closedBall o r) (hx : dist x.val o ≤ R+1) (ht : dist (T x.val) o ≤ R)
    (hDepth : dist x.val (T x.val) ≤ 1) :
    ∃ t : closedBall o r, t.val = T x.val ∧ (F t).val = U (F x).val := by
  apply observed_nearest_core_projection_at_depth (depth := 1) hR (by norm_num)
    (by simpa only [mul_one] using hr) F hF T U _ hNearT hNearU x hx ht hDepth
  simpa only [mul_one] using hCore

/-- Since the chosen representatives exhaust the actual cusp classes,
the range of the original vertical projection is the core already read
by the short primitive deck test. -/
theorem actual_unit_cusp_range_iff
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ)
    (x : OrbitSurface Γ) :
    x ∈ range T ↔ ∀ c : ParabolicCuspClass Γ, x ∉ cuspClassRegionAt Γ unitCuspCut c := by
  have hC (c : ParabolicCuspClass Γ) :=
    actual_unit_cusp_region_eq_cut Γ (P c) (g c) (hFrame c)
  simp only [hClass] at hC
  simp only [hRange,hC,mem_compl_iff,mem_iUnion,not_exists]

/-- The same physical isometry sends every old depth-`depth` preimage of a
retained smaller Borel set into the corresponding depth-one preimage.
The cutoff uses the actual length-one cusp body. -/
theorem actual_unit_cusp_swath_map_forward_at_depth {o p : ℍ} {R r depth : ℝ}
    (hR : 0 ≤ R) (hdepth : 0 ≤ depth) (hr : 0 < r) (hMargin : R+2*depth+unitCuspCut < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (g' : ParabolicCuspClass Δ → primitiveParabolics Δ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
    (T : OrbitSurface Γ → OrbitSurface Γ) (T' : OrbitSurface Δ → OrbitSurface Δ)
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hClass' : ∀ c, Quotient.mk (parabolicCuspSetoid Δ) (g' c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1)
    (hFrame' : ∀ c, inFrame (P' c) (g' c).val = unipotent 1 ∨ inFrame (P' c) (g' c).val = -unipotent 1)
    (hVert : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hVert' : ∀ c z, z ∈ horoballStrip 1 1 →
      T' (OrbitSurface.projection Δ (P' c • z)) = physicalHorocyclePoint Δ (P' c) 1 (by norm_num) z.re)
    (hId : ∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) →
      T x = x)
    (hId' : ∀ x, (∀ c, x ∉ OrbitSurface.projection Δ '' ((fun z : ℍ => P' c • z) '' horoballStrip 1 1)) →
      T' x = x)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ)
    (hRange' : range T' = (⋃ c, OrbitSurface.projection Δ '' ((fun z : ℍ => P' c • z) '' horoballStrip 1 1))ᶜ)
    (B : Set (OrbitSurface Γ)) (B' : Set (OrbitSurface Δ))
    (hB : B ⊆ closedBall (OrbitSurface.projection Γ o) R)
    (hTargets : ∀ a : AmbientBall Γ (OrbitSurface.projection Γ o) r, a.val ∈ B → (F a).val ∈ B')
    (x : AmbientBall Γ (OrbitSurface.projection Γ o) r) (hx : x.val ∈ unitSwathPreimageAt Γ depth P B) :
    (F x).val ∈ unitSwathPreimageAt Δ depth P' B' := by
  have hCore (a : AmbientBall Γ (OrbitSurface.projection Γ o) r)
      (ha : dist a.val (OrbitSurface.projection Γ o) ≤ R+2*depth) :
      a.val ∈ range T ↔ (F a).val ∈ range T' := by
    rw [actual_unit_cusp_range_iff Γ g P T hClass hFrame hRange,
      actual_unit_cusp_range_iff Δ g' P' T' hClass' hFrame' hRange']
    apply actual_unit_cusp_core_read_ambient Γ Δ hr F hF
    linarith
  obtain ⟨hxCore,hxDepth,hxB⟩ := (mem_unitSwathPreimageAt_iff Γ depth g P T hFrame hVert hRange B x.val).mp hx
  have hNear := actual_unit_cusp_projection_nearest_unique Γ g P T hFrame hVert hId hRange
  have hNear' := actual_unit_cusp_projection_nearest_unique Δ g' P' T' hFrame' hVert' hId' hRange'
  have hFoot : dist (T x.val) (OrbitSurface.projection Γ o) ≤ R := mem_closedBall.mp (hB hxB)
  have hxR : dist x.val (OrbitSurface.projection Γ o) ≤ R+depth :=
    (dist_triangle _ (T x.val) _).trans (by linarith)
  obtain ⟨u,hu,hu'⟩ := observed_nearest_core_projection_at_depth hR hdepth
    (show R+2*depth ≤ r by linarith [unitCuspCut_pos]) F hF T T' hCore
    (fun a b hb => (hNear a b hb).1) hNear' x hxR hFoot hxDepth
  apply (mem_unitSwathPreimageAt_iff Δ depth g' P' T' hFrame' hVert' hRange' B' (F x).val).mpr
  refine ⟨fun hc => hxCore ((hCore x (by linarith [hdepth])).mpr hc),?_,?_⟩
  · rw [←hu']
    exact (F.dist_eq x u).trans_le (by change dist x.val u.val ≤ _; rwa [hu])
  · rw [←hu']
    exact hTargets u (by rwa [hu])

/-- The same physical isometry sends every old depth-one preimage of a
retained smaller Borel set into the corresponding depth-one preimage.
The cutoff uses the actual length-one cusp body. -/
theorem actual_unit_cusp_swath_map_forward {o p : ℍ} {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 < r) (hMargin : R+2+unitCuspCut < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le)
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (g' : ParabolicCuspClass Δ → primitiveParabolics Δ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
    (T : OrbitSurface Γ → OrbitSurface Γ) (T' : OrbitSurface Δ → OrbitSurface Δ)
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hClass' : ∀ c, Quotient.mk (parabolicCuspSetoid Δ) (g' c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1)
    (hFrame' : ∀ c, inFrame (P' c) (g' c).val = unipotent 1 ∨ inFrame (P' c) (g' c).val = -unipotent 1)
    (hVert : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hVert' : ∀ c z, z ∈ horoballStrip 1 1 →
      T' (OrbitSurface.projection Δ (P' c • z)) = physicalHorocyclePoint Δ (P' c) 1 (by norm_num) z.re)
    (hId : ∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) →
      T x = x)
    (hId' : ∀ x, (∀ c, x ∉ OrbitSurface.projection Δ '' ((fun z : ℍ => P' c • z) '' horoballStrip 1 1)) →
      T' x = x)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ)
    (hRange' : range T' = (⋃ c, OrbitSurface.projection Δ '' ((fun z : ℍ => P' c • z) '' horoballStrip 1 1))ᶜ)
    (B : Set (OrbitSurface Γ)) (B' : Set (OrbitSurface Δ))
    (hB : B ⊆ closedBall (OrbitSurface.projection Γ o) R)
    (hTargets : ∀ a : AmbientBall Γ (OrbitSurface.projection Γ o) r, a.val ∈ B → (F a).val ∈ B')
    (x : AmbientBall Γ (OrbitSurface.projection Γ o) r) (hx : x.val ∈ unitSwathPreimage Γ P B) :
    (F x).val ∈ unitSwathPreimage Δ P' B' := by
  simpa only [unitSwathPreimage] using
    actual_unit_cusp_swath_map_forward_at_depth Γ Δ (depth := 1) hR (by norm_num) hr
      (by simpa only [mul_one] using hMargin) F hF g g' P P' T T' hClass hClass' hFrame hFrame'
      hVert hVert' hId hId' hRange hRange' B B' hB hTargets x hx

end WP.V5.Spectral.ActualFilledNormal
