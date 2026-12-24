import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.LocalTwoSideEvent
import Papers.WP.Proof.Local.CutTree.WallGerms

/-! A genuine simple waist with no finite side has the two large local
area certificates at points from any fixed dense set of lifted roots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WordGraphBorel WP.V5.Local.CutTree
open WP.V5.Local.WindowGroup WP.V5.Local.Factorial
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- Two points from any dense lifted set can be joined by an actual
straight chord crossing the designated axis and no other waist lift. -/
theorem dense_single_waist_crossing (Γ : SurfaceGroup) (a : PSL2)
    (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a) (hS : hasSimpleWaistTrace Γ a)
    (D : Set ℍ) (hD : Dense D) :
    ∃ x ∈ D, ∃ y ∈ D, singleWaistCrossing Γ a x y := by
  obtain ⟨f, hf, P, hP, hF⟩ := ha
  let b : PSLAxis Γ :=
    ⟨⟨a, hp.1⟩, f, hf, P, hP, hF,
      fun g m hm he => hp.2.2 g.val g.property m hm (congrArg Subtype.val he)⟩
  let cut : Fin 1 → PSLAxis Γ := fun _ => b
  have hCut : IsSimpleCut Γ cut :=
    ⟨fun _ => (hasSimpleWaistTrace_iff_proj_injective Γ a hp.1 f hf P hP hF).mp hS,
      fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  let L : LiftedWall Γ cut := ⟨range f, 0, 1, by
    simp only [cut, b, Subgroup.coe_one, one_smul, Set.image_id']⟩
  have hAxis : axisSet a = L.val := axisSet_eq_range a f hf P hP hF
  have hWalls : translatedAxis Γ a = ⋃ M : LiftedWall Γ cut, M.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨g,w,hw,rfl⟩ := mem_iUnion.mp hz
      have hw' : w ∈ range f := (axisSet_eq_range a f hf P hP hF) ▸ hw
      exact mem_iUnion.mpr ⟨⟨(fun x : ℍ => g.val • x) '' range f, 0, g, rfl⟩,
        w, hw', rfl⟩
    · intro hz
      obtain ⟨M,hM⟩ := mem_iUnion.mp hz
      obtain ⟨i,g,h⟩ := M.property
      rw [h] at hM
      obtain ⟨w,hw,rfl⟩ := hM
      exact mem_iUnion.mpr ⟨g,w,hAxis.symm ▸ hw,rfl⟩
  let z := f 0
  have hz : z ∈ L.val := mem_range_self 0
  obtain ⟨U,hU,hzU,_,hDis⟩ := exists_wall_germ Γ cut hCut L hz
  have hImg : IsOpen (klein '' U) := klein_chart_openEmbedding.isOpenMap _ hU
  obtain ⟨δ,hδ,hInside⟩ := Metric.mem_nhds_iff.mp (hImg.mem_nhds (mem_image_of_mem klein hzU))
  let V := klein ⁻¹' ball (klein z) δ
  have hV : IsOpen V := isOpen_ball.preimage continuous_klein
  have hzV : z ∈ V := mem_ball_self hδ
  have hVU : V ⊆ U := by
    intro w hw
    obtain ⟨w',hw',he⟩ := hInside hw
    exact (klein_injective he) ▸ hw'
  obtain ⟨⟨u,hu,hPos⟩,⟨v,hv,hNeg⟩⟩ := wall_both_signs_in_neighborhood Γ cut L hz V hV hzV
  let A := {w : ℍ | w ∈ V ∧ 0 < wallValue Γ cut L w}
  let B := {w : ℍ | w ∈ V ∧ wallValue Γ cut L w < 0}
  have hA : IsOpen A := hV.inter (isOpen_lt continuous_const (wallValue_continuous Γ cut L))
  have hB : IsOpen B := hV.inter (isOpen_lt (wallValue_continuous Γ cut L) continuous_const)
  obtain ⟨x,hx,hxD⟩ := hD.inter_open_nonempty A hA ⟨u,hu,hPos⟩
  obtain ⟨y,hy,hyD⟩ := hD.inter_open_nonempty B hB ⟨v,hv,hNeg⟩
  obtain ⟨hxV,hxP⟩ := hx
  obtain ⟨hyV,hyP⟩ := hy
  have hOnly (w : ℍ) (hw : w ∈ V) (hwall : w ∈ translatedAxis Γ a) : w ∈ L.val := by
    rw [hWalls] at hwall
    obtain ⟨M,hM⟩ := mem_iUnion.mp hwall
    by_cases he : M = L
    · exact he ▸ hM
    · exact (Set.disjoint_left.mp (hDis M he) (hVU hw) hM).elim
  refine ⟨x,hxD,y,hyD,fun h => hxP.ne' ((wallValue_eq_zero_iff Γ cut L x).mpr
    (hOnly x hxV h)), fun h => hyP.ne ((wallValue_eq_zero_iff Γ cut L y).mpr
    (hOnly y hyV h)), ?_, ?_⟩
  have hBlend (t : unitInterval) : wallValue Γ cut L (kleinSegment x y t) =
      (1-t.val)*wallValue Γ cut L x+t.val*wallValue Γ cut L y := by
    unfold wallValue
    rw [klein_kleinSegment, ← AffineMap.lineMap_apply_module, ContinuousAffineMap.apply_lineMap,
      AffineMap.lineMap_apply_ring]
  · let p := wallValue Γ cut L x
    let q := wallValue Γ cut L y
    have hden : 0 < p-q := sub_pos.mpr (hyP.trans hxP)
    let t : unitInterval := ⟨p/(p-q), div_nonneg hxP.le hden.le,
      (div_le_one hden).mpr (by linarith only [hyP])⟩
    refine ⟨t, ?_⟩
    rw [hAxis, ← wallValue_eq_zero_iff, hBlend]
    change (1-p/(p-q))*p+p/(p-q)*q = 0
    field_simp [hden.ne']
    ring
  · intro t ht
    rw [hAxis]
    apply hOnly _ _ ht
    change klein (kleinSegment x y t) ∈ ball (klein z) δ
    rw [klein_kleinSegment]
    exact (convex_ball (klein z) δ) hxV hyV (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

/-- Pointwise capture of a nearby waist all of whose whole sides are
infinite. The dense witnesses and their two area certificates use one
common eventually large integer radius. -/
theorem no_finite_side_detected_by_two_large_local_areas
    (D : Set ℍ) (hD : Dense D) (R d L : ℝ) (M : ℝ≥0∞) (hM : M < ⊤)
    (Γ : SurfaceGroup) (a : PSL2) (ha : nearbySimpleWaist R d L Γ a)
    (hInfinite : ∀ x : ℍ, x ∉ translatedAxis Γ a → waistOpenSideArea Γ a x = ⊤) :
    ∃ m : ℕ, hasTwoLargeLocalWaistSides D R d L m M Γ := by
  obtain ⟨x,hx,y,hy,hCross⟩ := dense_single_waist_crossing Γ a ha.1 ha.2.1 ha.2.2.1 D hD
  obtain ⟨m,hm₁,hm₂⟩ := two_infinite_waist_sides_detected_locally Γ a x y M hM
    (hInfinite x hCross.1) (hInfinite y hCross.2.1)
  obtain ⟨r,hr⟩ := exists_nat_ge (max (dist UpperHalfPlane.I x) (dist UpperHalfPlane.I y))
  let k := max r m
  have hm : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right r m
  have hr' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left r m
  refine ⟨k,a,ha,x,hx,y,hy,((max_le_iff.mp hr).1).trans hr',
    ((max_le_iff.mp hr).2).trans hr',hCross,?_,?_⟩
  · exact hm₁.trans_le (localWaistSideArea_mono Γ a x hm)
  · exact hm₂.trans_le (localWaistSideArea_mono Γ a y hm)

/-- X.1's final almost-sure exhaustion, on the same framed law as W.4.
The finite prelimit estimate is explicit at each physical box and shared
threshold. The radius index stays fixed during the prelimit limit. -/
theorem ae_finite_waist_side_of_prelimit_box_bounds
    (D : Set ℍ) (hD : D.Countable) (hDense : Dense D)
    (μ : Measure SurfaceGroup) (ν : ℕ → Measure SurfaceGroup)
    [IsFiniteMeasure μ] [∀ k, IsFiniteMeasure (ν k)]
    (hTV : ∀ n : ℕ, Tendsto (fun k => totalVariationDistance
        ((ν k).map (fun Γ => actualFullWindow Γ n))
        (μ.map (fun Γ => actualFullWindow Γ n))) atTop (𝓝 0))
    (hBounds : ∀ (R L : ℕ) (ε : ℝ), 0 < ε → ∃ K : ℕ,
      ∀ m : ℕ, ∀ᶠ k in atTop,
        ((ν k) {Γ | hasTwoLargeLocalWaistSides D R 0 L m
          (ENNReal.ofReal (2*Real.pi*(K : ℝ))) Γ}).toReal ≤ ε) :
    ∀ᵐ Γ ∂μ, ∀ a : PSL2, IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a →
      ∃ x : ℍ, x ∉ translatedAxis Γ a ∧ waistOpenSideArea Γ a x < ⊤ := by
  let F (R L : ℕ) : Set SurfaceGroup := {Γ |
    ∃ a : PSL2, nearbySimpleWaist R 0 L Γ a ∧
      ∀ x : ℍ, x ∉ translatedAxis Γ a → waistOpenSideArea Γ a x = ⊤}
  have hF (R L : ℕ) : μ (F R L) = 0 := by
    by_contra h
    have hp : 0 < (μ (F R L)).toReal := ENNReal.toReal_pos h (measure_ne_top _ _)
    let ε := (μ (F R L)).toReal / 2
    have hε : 0 < ε := by positivity
    obtain ⟨K,hK⟩ := hBounds R L ε hε
    let M := ENNReal.ofReal (2*Real.pi*(K : ℝ))
    have hSub : F R L ⊆ ⋃ m : ℕ, {Γ | hasTwoLargeLocalWaistSides D R 0 L m M Γ} := by
      rintro Γ ⟨a,ha,hInf⟩
      obtain ⟨m,hm⟩ := no_finite_side_detected_by_two_large_local_areas D hDense R 0 L M
        ENNReal.ofReal_lt_top Γ a ha hInf
      exact mem_iUnion.mpr ⟨m,hm⟩
    have hb := twoLargeLocalWaistSides_union_measure_le D hD R 0 L M (Nat.cast_nonneg L)
      μ ν hTV ε hK
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hSub).trans hb)
    rw [ENNReal.toReal_ofReal hε.le] at hReal
    change (μ (F R L)).toReal ≤ (μ (F R L)).toReal / 2 at hReal
    linarith only [hReal,hp]
  let B := ⋃ R : ℕ, ⋃ L : ℕ, F R L
  have hB : μ B = 0 := measure_iUnion_null fun R => measure_iUnion_null (hF R)
  have hOutside : ∀ᵐ Γ ∂μ, Γ ∉ B := by
    apply ae_iff.mpr
    rw [show {Γ : SurfaceGroup | ¬ Γ ∉ B} = B from by ext Γ; simp]
    exact hB
  filter_upwards [hOutside] with Γ hΓ
  intro a hp hAx hS
  obtain ⟨f,hf,P,hP,hTrans⟩ := hAx
  obtain ⟨R,hR⟩ := exists_nat_ge (dist UpperHalfPlane.I (f 0))
  obtain ⟨L,hL⟩ := exists_nat_ge P
  have hNear : nearbySimpleWaist R 0 L Γ a := by
    refine ⟨hp,⟨f,hf,P,hP,hTrans⟩,hS,?_,f 0,?_,?_⟩
    · rw [pslWaistLength_eq_period a f hf P hP hTrans]
      exact ⟨hP.le,hL⟩
    · simpa only [mem_closedBall,dist_comm] using hR
    · rw [axisSet_eq_range a f hf P hP hTrans]
      exact mem_range_self _
  by_contra! hBad
  apply hΓ
  exact mem_iUnion.mpr ⟨R,mem_iUnion.mpr ⟨L,a,hNear,fun x hx =>
    top_unique (hBad x hx)⟩⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
