import Mathlib.Geometry.Manifold.ChartedSpace
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion

/-! Finite prescribed point motion in a connected complex charted surface,
supported in a compact set away from any additional finite protected set. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Function Metric Set
open scoped Topology

namespace WP.Topology.SurfaceMarkedPointMotion

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

private theorem preconnected_punctured_ball (z : ℂ) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball z r \ {z}) := by
  let e := OpenPartialHomeomorph.univBall (E := ℂ) z r
  have hSource : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hTarget : e.target = ball z r := OpenPartialHomeomorph.univBall_target _ hr
  have hInjective : Injective e := by
    intro a b h
    exact e.injOn (show a ∈ e.source by rw [hSource]; exact mem_univ a)
      (show b ∈ e.source by rw [hSource]; exact mem_univ b) h
  have hFinite : (e ⁻¹' {z}).Finite := (finite_singleton z).preimage hInjective.injOn
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.rank_eq,rank_prod',Module.rank_self]
    norm_num
  have hConn : IsPreconnected (e ⁻¹' {z})ᶜ :=
    (hFinite.countable.isConnected_compl_of_one_lt_rank hRank).isPreconnected
  have hImage : e '' (e ⁻¹' {z})ᶜ = ball z r \ {z} := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hTarget ▸ e.map_source (hSource ▸ mem_univ w),hw⟩
    · rintro ⟨hy,hyne⟩
      have hyt : y ∈ e.target := hTarget ▸ hy
      exact ⟨e.symm y,by simpa only [mem_compl_iff,mem_preimage,e.right_inv hyt],e.right_inv hyt⟩
  rw [← hImage]
  exact hConn.image e (e.continuousOn.mono (hSource.symm ▸ subset_univ _))

omit [T2Space X] in
private theorem small_chart_ball (U : Set X) (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ r > 0, ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target ∩
      (chartAt ℂ x).symm ⁻¹' U := by
  let e := chartAt ℂ x
  have hx' : e x ∈ e.target ∩ e.symm ⁻¹' U := ⟨e.map_source (mem_chart_source ℂ x),
    by simpa only [mem_preimage,e.left_inv (mem_chart_source ℂ x)]⟩
  exact Metric.isOpen_iff.mp
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target hU) (e x) hx'

omit [T2Space X] in
private theorem punctured_chart_neighborhood (U : Set X) (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ B ⊆ U ∧ IsPreconnected (B \ {x}) := by
  let e := chartAt ℂ x
  obtain ⟨r,hr,hBall⟩ := small_chart_ball U hU hx
  let C := ball (e x) r
  let B := e.symm '' C
  have hCt : C ⊆ e.target := fun _ hz => (hBall hz).1
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hxB : x ∈ B := ⟨e x,mem_ball_self hr,e.left_inv hxs⟩
  refine ⟨B,(e.symm.isOpen_image_iff_of_subset_source hCt).mpr isOpen_ball,hxB,
    ?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (hBall hz).2
  have hImage : e.symm '' (C \ {e x}) = B \ {x} := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,hzne⟩,rfl⟩
      refine ⟨⟨z,hz,rfl⟩,fun h => hzne ?_⟩
      have h' : e.symm z = x := mem_singleton_iff.mp h
      rw [← e.left_inv hxs] at h'
      exact mem_singleton_iff.mpr (e.symm.injOn (hCt hz) (e.map_source hxs) h')
    · rintro ⟨⟨z,hz,rfl⟩,hne⟩
      refine ⟨z,⟨hz,fun h => hne ?_⟩,rfl⟩
      rw [mem_singleton_iff.mp h,e.left_inv hxs]
      exact mem_singleton x
  rw [← hImage]
  exact (preconnected_punctured_ball (e x) r hr).image e.symm
    (e.continuousOn_symm.mono (sdiff_subset.trans hCt))

private theorem preconnected_open_diff_singleton (U : Set X) (hU : IsOpen U)
    (hUConn : IsPreconnected U) (x : X) : IsPreconnected (U \ {x}) := by
  by_cases hx : x ∈ U
  · obtain ⟨B,hB,hxB,hBU,hBC⟩ := punctured_chart_neighborhood U hU hx
    let V := U \ {x}
    have hV : IsOpen V := hU.sdiff isClosed_singleton
    intro L R hL hR hCover hLeft hRight
    by_contra hNone
    let A := V ∩ L
    let D := V ∩ R
    have hA : IsOpen A := hV.inter hL
    have hD : IsOpen D := hV.inter hR
    have hDisj : Disjoint A D := disjoint_left.mpr fun z hz hz' =>
      hNone ⟨z,hz.1,hz.2,hz'.2⟩
    have hVAD : V ⊆ A ∪ D := fun z hz =>
      (hCover hz).elim (fun hl => Or.inl ⟨hz,hl⟩) (fun hr => Or.inr ⟨hz,hr⟩)
    have hBV : B \ {x} ⊆ V := sdiff_subset_sdiff_left hBU
    have hExtend {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q)
        (hPQ : Disjoint P Q) (hVPQ : V ⊆ P ∪ Q) (hBQP : B \ {x} ⊆ P)
        (hQV : Q ⊆ V) (hQN : Q.Nonempty) : False := by
      have hBoth : Disjoint (P ∪ B) Q := by
        refine disjoint_left.mpr fun z hz hq => ?_
        exact disjoint_left.mp hPQ (hz.elim id (fun hb => hBQP ⟨hb,(hQV hq).2⟩)) hq
      have hUCover : U ⊆ (P ∪ B) ∪ Q := by
        intro z hz
        by_cases hzx : z ∈ ({x} : Set X)
        · exact Or.inl (Or.inr ((mem_singleton_iff.mp hzx).symm ▸ hxB))
        · exact (hVPQ ⟨hz,hzx⟩).elim (fun hp => Or.inl (Or.inl hp)) Or.inr
      have hFirst := (hUConn.subset_or_subset (hP.union hB) hQ hBoth hUCover)
      rcases hFirst with hUP | hUQ
      · obtain ⟨q,hq⟩ := hQN
        exact disjoint_left.mp hBoth (hUP (hQV hq).1) hq
      · exact (hQV (hUQ hx)).2 (mem_singleton x)
    rcases hBC.subset_or_subset hA hD hDisj (hBV.trans hVAD) with hBA | hBD
    · exact hExtend hA hD hDisj hVAD hBA inter_subset_left hRight
    · exact hExtend hD hA hDisj.symm (by rwa [union_comm]) hBD inter_subset_left hLeft
  · have hEq : U \ {x} = U := by
      ext z
      exact ⟨And.left,fun hz => ⟨hz,fun h => hx ((mem_singleton_iff.mp h) ▸ hz)⟩⟩
    rwa [hEq]

theorem preconnected_open_diff_finite (U : Set X) (hU : IsOpen U) (hC : IsPreconnected U)
    (S : Set X) (hS : S.Finite) : IsPreconnected (U \ S) := by
  classical
  obtain ⟨I,rfl⟩ := hS.exists_finset_coe
  clear hS
  induction I using Finset.induction_on with
  | empty => simpa using hC
  | @insert x I hx ih =>
    have hEq : U \ (↑(insert x I) : Set X) = (U \ (↑I : Set X)) \ {x} := by
      ext z
      simp only [Finset.coe_insert,Set.mem_sdiff,mem_insert_iff,mem_singleton_iff]
      tauto
    rw [hEq]
    exact preconnected_open_diff_singleton _ (hU.sdiff I.finite_toSet.isClosed) ih x

private def Within (U : Set X) (f : X ≃ₜ X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ EqOn f id Kᶜ

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem within_refl (U : Set X) : Within U (Homeomorph.refl X) :=
  ⟨∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem Within.symm {U : Set X} {f : X ≃ₜ X} (hf : Within U f) :
    Within U f.symm := by
  obtain ⟨K,hK,hKU,hFix⟩ := hf
  exact ⟨K,hK,hKU,fun x hx => f.symm_apply_eq.mpr (hFix hx).symm⟩

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem Within.trans {U : Set X} {f g : X ≃ₜ X}
    (hf : Within U f) (hg : Within U g) : Within U (f.trans g) := by
  obtain ⟨K,hK,hKU,hf⟩ := hf
  obtain ⟨L,hL,hLU,hg⟩ := hg
  refine ⟨K ∪ L,hK.union hL,union_subset hKU hLU,fun x hx => ?_⟩
  change g (f x) = x
  rw [show f x = x from hf (fun h => hx (Or.inl h))]
  exact hg (fun h => hx (Or.inr h))

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem Within.mono {U V : Set X} {f : X ≃ₜ X}
    (hf : Within U f) (hUV : U ⊆ V) : Within V f := by
  obtain ⟨K,hK,hKU,hFix⟩ := hf
  exact ⟨K,hK,hKU.trans hUV,hFix⟩

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem Within.eq_outside {U : Set X} {f : X ≃ₜ X}
    (hf : Within U f) {x : X} (hx : x ∉ U) : f x = x := by
  obtain ⟨K,_,hKU,hFix⟩ := hf
  exact hFix (fun h => hx (hKU h))

private theorem mapsTo_of_eq_outside {Y : Type*} [TopologicalSpace Y] {U : Set Y}
    (f : Y ≃ₜ Y) (hFix : EqOn f id Uᶜ) : MapsTo f U U := by
  intro x hx
  by_contra hy
  have he : f x = x := f.injective (hFix hy)
  exact hy (he.symm ▸ hx)

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem Within.mapsTo {U : Set X} {f : X ≃ₜ X} (hf : Within U f) : MapsTo f U U :=
  mapsTo_of_eq_outside f (fun _ => hf.eq_outside)

variable {Y : Type*} [TopologicalSpace Y]

private def chartExtendFun (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y) (x : X) : X := by
  classical
  exact if x ∈ e.source then e.symm (f (e x)) else x

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem chartExtendFun_of_mem (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {x : X} (hx : x ∈ e.source) : chartExtendFun e f x = e.symm (f (e x)) := by
  classical
  simp [chartExtendFun,hx]

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem chartExtendFun_of_notMem (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {x : X} (hx : x ∉ e.source) : chartExtendFun e f x = x := by
  classical
  simp [chartExtendFun,hx]

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem chartExtend_eq_outside (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {K : Set Y} (hFix : EqOn f id Kᶜ) : EqOn (chartExtendFun e f) id (e.symm '' K)ᶜ := by
  intro x hx
  by_cases hxs : x ∈ e.source
  · rw [chartExtendFun_of_mem e f hxs]
    have hOutside : e x ∉ K := fun h => hx ⟨e x,h,e.left_inv hxs⟩
    rw [show f (e x) = e x from hFix hOutside,e.left_inv hxs]
    rfl
  · exact chartExtendFun_of_notMem e f hxs

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem chartExtend_maps_target (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {K : Set Y} (hKt : K ⊆ e.target) (hFix : EqOn f id Kᶜ) :
    MapsTo f e.target e.target :=
  mapsTo_of_eq_outside f (hFix.mono (compl_subset_compl.mpr hKt))

omit [ChartedSpace ℂ X] in
private theorem chartExtend_continuous (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target) (hFix : EqOn f id Kᶜ) :
    Continuous (chartExtendFun e f) := by
  have hMap := chartExtend_maps_target e f hKt hFix
  have hComp : ContinuousOn (e.symm ∘ f ∘ e) e.source :=
    e.continuousOn_symm.comp (f.continuous.comp_continuousOn e.continuousOn)
      (hMap.comp e.mapsTo)
  have hClosed : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ e.source
  · have hN : ∀ᶠ y in 𝓝 x, y ∈ e.source := e.open_source.mem_nhds hx
    have hEq : chartExtendFun e f =ᶠ[𝓝 x] e.symm ∘ f ∘ e := by
      filter_upwards [hN] with y hy
      exact chartExtendFun_of_mem e f hy
    exact ((hComp x hx).continuousAt (e.open_source.mem_nhds hx)).congr_of_eventuallyEq hEq
  · have hxK : x ∈ (e.symm '' K)ᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_target (hKt hz))
    have hN : ∀ᶠ y in 𝓝 x, y ∈ (e.symm '' K)ᶜ := hClosed.isOpen_compl.mem_nhds hxK
    have hEq : chartExtendFun e f =ᶠ[𝓝 x] id := by
      filter_upwards [hN] with y hy
      exact chartExtend_eq_outside e f hFix hy
    exact continuousAt_id.congr_of_eventuallyEq hEq

omit [T2Space X] [ChartedSpace ℂ X] in
private theorem chartExtend_leftInverse (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {K : Set Y} (hKt : K ⊆ e.target) (hFix : EqOn f id Kᶜ) :
    LeftInverse (chartExtendFun e f.symm) (chartExtendFun e f) := by
  intro x
  by_cases hx : x ∈ e.source
  · have htx : f (e x) ∈ e.target := chartExtend_maps_target e f hKt hFix (e.map_source hx)
    rw [chartExtendFun_of_mem e f hx,chartExtendFun_of_mem e f.symm (e.map_target htx),
      e.right_inv htx,Homeomorph.symm_apply_apply,e.left_inv hx]
  · rw [chartExtendFun_of_notMem e f hx,chartExtendFun_of_notMem e f.symm hx]

private def chartExtend (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target) (hFix : EqOn f id Kᶜ) : X ≃ₜ X :=
  have hInvFix : EqOn f.symm id Kᶜ := fun _ hx => f.symm_apply_eq.mpr (hFix hx).symm
  { toFun := chartExtendFun e f
    invFun := chartExtendFun e f.symm
    left_inv := chartExtend_leftInverse e f hKt hFix
    right_inv := chartExtend_leftInverse e f.symm hKt hInvFix
    continuous_toFun := chartExtend_continuous e f hK hKt hFix
    continuous_invFun := chartExtend_continuous e f.symm hK hKt hInvFix }

omit [ChartedSpace ℂ X] in
/-- Carry a homeomorphism with compact support through the actual chart
with the original local formula. -/
theorem exists_compactly_supported_chart_homeomorph (e : OpenPartialHomeomorph X Y) (f : Y ≃ₜ Y)
    (K : Set Y) (hK : IsCompact K) (hKt : K ⊆ e.target) (hFix : EqOn f id Kᶜ) :
    ∃ H : X ≃ₜ X, EqOn H id (e.symm '' K)ᶜ ∧
      ∀ x ∈ e.source, H x = e.symm (f (e x)) :=
  ⟨chartExtend e f hK hKt hFix,chartExtend_eq_outside e f hFix,
    fun _ hx => chartExtendFun_of_mem e f hx⟩

omit [ChartedSpace ℂ X] in
/-- Carry a planar homeomorphism with compact support into the original
surface chart, retaining its exact formula in that chart. -/
theorem exists_chart_supported_homeomorph (e : OpenPartialHomeomorph X ℂ) (f : ℂ ≃ₜ ℂ)
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ e.target) (hFix : EqOn f id Kᶜ) :
    ∃ H : X ≃ₜ X, EqOn H id (e.symm '' K)ᶜ ∧
      ∀ x ∈ e.source, H x = e.symm (f (e x)) :=
  exists_compactly_supported_chart_homeomorph e f K hK hKt hFix

omit [ChartedSpace ℂ X] in
private theorem chartExtendFamily_continuous {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph X ℂ) (f : T → ℂ ≃ₜ ℂ)
    (hf : Continuous (fun p : T × ℂ => f p.1 p.2))
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hFix : ∀ t, EqOn (f t) id Kᶜ) :
    Continuous (fun p : T × X => chartExtendFun e (f p.1) p.2) := by
  have hMap (t : T) := chartExtend_maps_target e (f t) hKt (hFix t)
  have hClosed : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.2 ∈ e.source
  · have hE : ContinuousAt (fun y : T × X => e y.2) x :=
      (e.continuousAt hx).comp continuous_snd.continuousAt
    have hF : ContinuousAt (fun y : T × X => f y.1 (e y.2)) x :=
      hf.continuousAt.comp (continuous_fst.continuousAt.prodMk hE)
    have hO : Tendsto e.symm (𝓝 (f x.1 (e x.2))) (𝓝 (e.symm (f x.1 (e x.2)))) :=
      e.symm.continuousAt (hMap x.1 (e.map_source hx))
    have hComp : ContinuousAt (fun y : T × X => e.symm (f y.1 (e y.2))) x := hO.comp hF
    apply hComp.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (e.open_source.mem_nhds hx)] with y hy
    exact chartExtendFun_of_mem e (f y.1) hy
  · have hxK : x.2 ∈ (e.symm '' K)ᶜ := by
      rintro ⟨z,hz,he⟩
      exact hx (he ▸ e.map_target (hKt hz))
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (hClosed.isOpen_compl.mem_nhds hxK)] with y hy
    exact chartExtend_eq_outside e (f y.1) (hFix y.1) hy

omit [ChartedSpace ℂ X] in
/-- A jointly continuous family and its inverse extend through the actual
supported chart with the same pointwise formulas at all times. -/
theorem exists_chart_supported_homeomorph_family {T : Type*} [TopologicalSpace T]
    (e : OpenPartialHomeomorph X ℂ) (f : T → ℂ ≃ₜ ℂ)
    (hf : Continuous (fun p : T × ℂ => f p.1 p.2))
    (hi : Continuous (fun p : T × ℂ => (f p.1).symm p.2))
    (K : Set ℂ) (hK : IsCompact K) (hKt : K ⊆ e.target) (hFix : ∀ t, EqOn (f t) id Kᶜ) :
    ∃ H : T → X ≃ₜ X,
      Continuous (fun p : T × X => H p.1 p.2) ∧
      Continuous (fun p : T × X => (H p.1).symm p.2) ∧
      (∀ t, EqOn (H t) id (e.symm '' K)ᶜ) ∧
      ∀ t, ∀ x ∈ e.source, H t x = e.symm (f t (e x)) := by
  let H (t : T) := chartExtend e (f t) hK hKt (hFix t)
  have hInv (t : T) : EqOn (f t).symm id Kᶜ :=
    fun _ hx => (f t).symm_apply_eq.mpr (hFix t hx).symm
  exact ⟨H,chartExtendFamily_continuous e f hf hK hKt hFix,
    chartExtendFamily_continuous e (fun t => (f t).symm) hi hK hKt hInv,
    fun t => chartExtend_eq_outside e (f t) (hFix t),fun t _ hx => chartExtendFun_of_mem e (f t) hx⟩

private theorem neighborhood_supported_move (U : Set X) (hU : IsOpen U) {x : X}
    (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V,
      ∃ f : X ≃ₜ X, Within U f ∧ f x = y := by
  let e := chartAt ℂ x
  obtain ⟨r,hr,hrU⟩ := small_chart_ball U hU hx
  let s := r / 2
  have hs : 0 < s := half_pos hr
  let B := ball (e x) s
  let K := closedBall (e x) s
  have hKB : K ⊆ ball (e x) r := closedBall_subset_ball (half_lt_self hr)
  have hBK : B ⊆ K := ball_subset_closedBall
  have hKt : K ⊆ e.target := fun _ hz => (hrU (hKB hz)).1
  let V := e.symm '' B
  have hV : IsOpen V :=
    (e.symm.isOpen_image_iff_of_subset_source (hBK.trans hKt)).mpr isOpen_ball
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  refine ⟨V,hV,⟨e x,mem_ball_self hs,e.left_inv hxs⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let p : ℂ := e x + (s+1 : ℝ)
  have hp : p ∉ B := by
    change ¬ dist (e x + (↑(s+1) : ℂ)) (e x) < s
    rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hSep {w : ℂ} (hw : w ∈ B) : w ∈ B \ {p} :=
    ⟨hw,fun he => hp ((mem_singleton_iff.mp he) ▸ hw)⟩
  obtain ⟨f,hFix,hMove⟩ :=
    WP.Topology.PlanarMarkedPointMotion.exists_supported_point_move_avoiding_singleton
      B isOpen_ball ((convex_ball (e x) s).isPreconnected) p (hSep (mem_ball_self hs)) (hSep hz)
  have hFix' : EqOn f id Kᶜ := hFix.mono (compl_subset_compl.mpr (sdiff_subset.trans hBK))
  let g := chartExtend e f (isCompact_closedBall _ _) hKt hFix'
  refine ⟨g,⟨e.symm '' K,(isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono hKt),?_,chartExtend_eq_outside e f hFix'⟩,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (hrU (hKB hw)).2
  · change chartExtendFun e f x = e.symm z
    rw [chartExtendFun_of_mem e f hxs,hMove]

private theorem exists_supported_move (U : Set X) (hU : IsOpen U) (hConn : IsPreconnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ f : X ≃ₜ X, Within U f ∧ f x = y := by
  let A := {z : X | ∃ f : X ≃ₜ X, Within U f ∧ f x = z}
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨f,hf,rfl⟩
    obtain ⟨V,hV,hxV,hMove⟩ := neighborhood_supported_move U hU (hf.mapsTo hx)
    refine Filter.mem_of_superset (hV.mem_nhds hxV) (fun w hw => ?_)
    obtain ⟨g,hg,hgw⟩ := hMove w hw
    exact ⟨f.trans g,hf.trans hg,hgw⟩
  have hB : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz,hzA⟩
    obtain ⟨V,hV,hzV,hMove⟩ := neighborhood_supported_move U hU hz
    refine Filter.mem_of_superset (hV.mem_nhds hzV) (fun w hw => ?_)
    obtain ⟨g,hg,hgw⟩ := hMove w hw
    refine ⟨hgw ▸ hg.mapsTo hz,?_⟩
    rintro ⟨f,hf,hfw⟩
    exact hzA ⟨f.trans g.symm,hf.trans hg.symm,
      by change g.symm (f x) = z; rw [hfw,← hgw,Homeomorph.symm_apply_apply]⟩
  have hUnion : U ⊆ A ∪ (U \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  have hDisj : Disjoint A (U \ A) := disjoint_left.mpr fun _ h h' => h'.2 h
  rcases hConn.subset_or_subset hA hB hDisj hUnion with h | h
  · exact h hy
  · exact False.elim ((h hx).2 ⟨Homeomorph.refl X,within_refl U,rfl⟩)

/-- A prescribed matching of finite labelled point families in any connected
open surface region is realized by an ambient homeomorphism. It has compact
support in that region away from every additional protected point. -/
theorem exists_homeomorph_matching_marks {ι : Type*} [Fintype ι]
    (U : Set X) (hU : IsOpen U) (hConn : IsPreconnected U)
    (S : Set X) (hS : S.Finite) (a b : ι → X) (ha : Injective a) (hb : Injective b)
    (haU : ∀ i, a i ∈ U \ S) (hbU : ∀ i, b i ∈ U \ S) :
    ∃ (e : X ≃ₜ X) (K : Set X), IsCompact K ∧ K ⊆ U \ S ∧
      EqOn e id Kᶜ ∧ ∀ i, e (a i) = b i := by
  classical
  let A := U \ S
  have hPartial (I : Finset ι) : ∃ e : X ≃ₜ X, Within A e ∧ ∀ i ∈ I, e (a i) = b i := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl X,within_refl A,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨e,he,hDone⟩ := ih
      let P := S ∪ b '' (I : Set ι)
      let V := U \ P
      have hP : P.Finite := hS.union (I.finite_toSet.image b)
      have hV : IsOpen V := hU.sdiff hP.isClosed
      have hVA : V ⊆ A := fun _ hz => ⟨hz.1,fun hs => hz.2 (Or.inl hs)⟩
      have hx0 := he.mapsTo (haU i)
      have hx : e (a i) ∈ V := by
        refine ⟨hx0.1,?_⟩
        rintro (hS' | ⟨j,hj,hEq⟩)
        · exact hx0.2 hS'
        · have heq : a j = a i := e.injective ((hDone j hj).trans hEq)
          exact hi ((ha heq) ▸ hj)
      have hy : b i ∈ V := by
        refine ⟨(hbU i).1,?_⟩
        rintro (hS' | ⟨j,hj,hEq⟩)
        · exact (hbU i).2 hS'
        · exact hi ((hb hEq) ▸ hj)
      obtain ⟨f,hf,hfi⟩ := exists_supported_move V hV (preconnected_open_diff_finite U hU hConn P hP) hx hy
      refine ⟨e.trans f,he.trans (hf.mono hVA),fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hfi
      · change f (e (a j)) = b j
        rw [hDone j hj]
        exact hf.eq_outside (fun hz => hz.2 (Or.inr ⟨j,hj,rfl⟩))
  obtain ⟨e,⟨K,hK,hKA,hFix⟩,hAll⟩ := hPartial Finset.univ
  exact ⟨e,K,hK,hKA,hFix,fun i => hAll i (Finset.mem_univ i)⟩

#print axioms exists_homeomorph_matching_marks

end WP.Topology.SurfaceMarkedPointMotion
