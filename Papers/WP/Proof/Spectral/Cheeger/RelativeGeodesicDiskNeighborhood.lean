import Papers.WP.Proof.Geometry.HyperbolicMetric
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskRemoval
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Thickening

/-! Exposed neighborhoods of embedded disks in an actual quotient surface. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem exists_open_injOn_of_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (hLocal : ∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn f W)
    {K : Set X} (hK : IsCompact K) (hI : InjOn f K) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ InjOn f V := by
  let G : Set (X × X) :=
    {p | f p.1 ≠ f p.2} ∪ ⋃ (W : Set X) (_ : IsOpen W ∧ InjOn f W), W ×ˢ W
  have hG : IsOpen G := by
    apply (isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)).union
    exact isOpen_iUnion (fun _ => isOpen_iUnion (fun hW => hW.1.prod hW.1))
  have hKG : K ×ˢ K ⊆ G := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : f x = f y
    · have he : x = y := hI hx hy hxy
      subst y
      obtain ⟨W, hW, hxW, hIW⟩ := hLocal x
      exact Or.inr (mem_iUnion.mpr ⟨W, mem_iUnion.mpr ⟨⟨hW, hIW⟩, ⟨hxW, hxW⟩⟩⟩)
    · exact Or.inl hxy
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := generalized_tube_lemma hK hK hG hKG
  refine ⟨U ∩ V, hU.inter hV, subset_inter hKU hKV, ?_⟩
  intro x hx y hy hxy
  rcases hUV (show (x, y) ∈ U ×ˢ V from ⟨hx.1, hy.2⟩) with hn | hp
  · exact False.elim (hn hxy)
  · obtain ⟨W, hW⟩ := mem_iUnion.mp hp
    obtain ⟨hIW, hxyW⟩ := mem_iUnion.mp hW
    exact hIW.2 hxyW.1 hxyW.2 hxy

/-- A locally injective continuous map remains injective on an open
neighborhood of an injective compact carrier. -/
theorem exists_open_local_injOn_neighborhood_of_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (hLocal : ∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn f W)
    {K : Set X} (hK : IsCompact K) (hI : InjOn f K) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ InjOn f V :=
  exists_open_injOn_of_compact f hf hLocal hK hI

/-- The injectivity of the quotient projection on a compact set persists
on some open neighborhood of that set. -/
theorem exists_open_projection_injOn_of_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set ℍ) (hK : IsCompact K) (hI : InjOn (OrbitSurface.projection Γ) K) :
    ∃ V : Set ℍ, IsOpen V ∧ K ⊆ V ∧ InjOn (OrbitSurface.projection Γ) V := by
  apply exists_open_injOn_of_compact _ (OrbitSurface.continuous_projection Γ) _ hK hI
  intro x
  obtain ⟨r, hr, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, fun y hy z hz h =>
    congrArg Subtype.val (hIso.injective
      (show (fun q : ball x r => OrbitSurface.projection Γ q.val) ⟨y, hy⟩ =
        (fun q : ball x r => OrbitSurface.projection Γ q.val) ⟨z, hz⟩ from h))⟩

/-- A planar annulus of nonnegative inner radius is preconnected. -/
theorem isPreconnected_planar_annulus {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    IsPreconnected (ball (0 : ℂ) r \ closedBall 0 s) := by
  let polar : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hPolar : Continuous polar := continuous_fst.smul continuous_snd
  have hsphere : IsPreconnected (sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by simp) (0 : ℂ) (by norm_num : 0 ≤ (1 : ℝ))).isPreconnected
  have himage : polar '' (Ioo s r ×ˢ sphere (0 : ℂ) 1) =
      ball (0 : ℂ) r \ closedBall 0 s := by
    ext z
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu
      have hn : ‖t • u‖ = t := by
        rw [norm_smul, hu', Real.norm_eq_abs, abs_of_pos (hs.trans_lt ht.1), mul_one]
      change dist (t • u) 0 < r ∧ ¬ dist (t • u) 0 ≤ s
      rw [dist_zero_right, hn, not_le]
      exact ⟨ht.2, ht.1⟩
    · intro hz
      have hz' : ‖z‖ < r ∧ s < ‖z‖ := by
        simpa [mem_ball, mem_closedBall, dist_zero_right, not_le] using hz
      have hn : 0 < ‖z‖ := hs.trans_lt hz'.2
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨hz'.2, hz'.1⟩, ?_⟩, ?_⟩
      · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      · change ‖z‖ • (‖z‖⁻¹ • z) = z
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [← himage]
  exact (isPreconnected_Ioo.prod hsphere).image _ hPolar.continuousOn

/-- A planar annulus of inner radius one is connected. -/
theorem isPreconnected_unit_annulus (r : ℝ) :
    IsPreconnected (ball (0 : ℂ) r \ closedBall 0 1) :=
  isPreconnected_planar_annulus zero_le_one r

/-- A puncture has arbitrarily small quotient disk neighborhoods whose
punctured complement is preconnected. The proof uses only local
injectivity of the original projection and the planar annulus. -/
theorem exists_punctured_projection_disk_neighborhood
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : ℂ ≃ₜ ℍ) {W : Set (OrbitSurface Γ)} (hW : IsOpen W)
    (hPoint : OrbitSurface.projection Γ (e 0) ∈ W) :
    ∃ U : Set (OrbitSurface Γ), IsOpen U ∧ U ⊆ W ∧
      OrbitSurface.projection Γ (e 0) ∈ U ∧ IsPreconnected U ∧
      IsPreconnected (U \ {OrbitSurface.projection Γ (e 0)}) := by
  let π := OrbitSurface.projection Γ
  have hπ := OrbitSurface.continuous_projection Γ
  have hπO := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  obtain ⟨V, hV, hKV, hIV⟩ := exists_open_projection_injOn_of_compact Γ {e 0}
    isCompact_singleton (injOn_singleton _ _)
  have he0 : e 0 ∈ V := hKV (mem_singleton _)
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp
    ((hV.inter (hW.preimage hπ)).preimage e.continuous)
    0 (show (0 : ℂ) ∈ e ⁻¹' (V ∩ π ⁻¹' W) from ⟨he0, hPoint⟩)
  let U := π '' (e '' ball (0 : ℂ) r)
  have hCenter : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  refine ⟨U, hπO _ (e.isOpenMap _ isOpen_ball), ?_, ⟨e 0, ⟨0, hCenter, rfl⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hrO hz).2
  · exact (convex_ball (0 : ℂ) r).isPreconnected.image _ e.continuous.continuousOn |>.image
      _ hπ.continuousOn
  have hEq : U \ {π (e 0)} = (π ∘ e) '' (ball 0 r \ {(0 : ℂ)}) := by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hn⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rintro h
      rcases mem_singleton_iff.mp h with rfl
      exact hn (mem_singleton _)
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      refine ⟨⟨e z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
      intro heq
      exact hz0 (mem_singleton_iff.mpr (e.injective (hIV (hrO hz).1 he0
        (mem_singleton_iff.mp heq))))
  rw [hEq]
  apply IsPreconnected.image _ _ (hπ.comp e.continuous).continuousOn
  simpa [Metric.closedBall_zero] using isPreconnected_planar_annulus (s := 0) le_rfl r

/-- Removing finitely many projected disk centers preserves a basis of
preconnected punctured neighborhoods, with each neighborhood contained
in the prescribed open subset of the actual quotient. -/
theorem exists_finite_punctured_projection_neighborhood
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {P W : Set (OrbitSurface Γ)} (hP : P.Finite) (hW : IsOpen W)
    {x : OrbitSurface Γ} (hx : x ∈ W) :
    ∃ U : Set (OrbitSurface Γ), IsOpen U ∧ U ⊆ W ∧ x ∈ U ∧ IsPreconnected (U \ P) := by
  let p := OrbitSurface.projection Γ
  obtain ⟨z, rfl⟩ := (OrbitSurface.isOpenQuotientMap_projection Γ).surjective x
  let c : ℍ ≃ₜ ℂ := fermiChart.trans Complex.equivRealProdCLM.toHomeomorph.symm
  let e : ℂ ≃ₜ ℍ := (Homeomorph.addRight (c z)).trans c.symm
  have he : e 0 = z := by
    change c.symm (0 + c z) = z
    rw [zero_add, c.symm_apply_apply]
  let W' := W \ (P \ {p z})
  have hW' : IsOpen W' := hW.sdiff (hP.sdiff).isClosed
  have hxW' : p (e 0) ∈ W' := by rw [he]; exact ⟨hx, fun h => h.2 (mem_singleton _)⟩
  obtain ⟨U, hU, hUW, hxU, hConnected, hPunctured⟩ :=
    exists_punctured_projection_disk_neighborhood Γ e hW' hxW'
  rw [he] at hxU hPunctured
  refine ⟨U, hU, hUW.trans sdiff_subset, hxU, ?_⟩
  have hUnique (y : OrbitSurface Γ) (hy : y ∈ U) (hyP : y ∈ P) : y ∈ ({p z} : Set (OrbitSurface Γ)) := by
    by_contra hn
    exact (hUW hy).2 ⟨hyP, hn⟩
  by_cases hxP : p z ∈ P
  · have hEq : U \ P = U \ {p z} := by
      refine Subset.antisymm (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hxP)) ?_
      intro y hy
      exact ⟨hy.1, fun hyP => hy.2 (hUnique y hy.1 hyP)⟩
    rwa [hEq]
  · have hEq : U \ P = U := by
      apply Subset.antisymm sdiff_subset
      intro y hy
      refine ⟨hy, fun hyP => ?_⟩
      have heq : y = p z := mem_singleton_iff.mp (hUnique y hy hyP)
      exact hxP (heq ▸ hyP)
    rwa [hEq]

private theorem exists_ball_gt_one_subset_open {O : Set ℂ} (hO : IsOpen O)
    (hKO : closedBall (0 : ℂ) 1 ⊆ O) :
    ∃ r : ℝ, 1 < r ∧ ball (0 : ℂ) r ⊆ O := by
  obtain ⟨ε, hε, hsub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO hKO
  refine ⟨1 + ε, by linarith, fun z hz => hsub (mem_thickening_iff.mpr ?_)⟩
  by_cases hzK : z ∈ closedBall (0 : ℂ) 1
  · exact ⟨z, hzK, by simpa using hε⟩
  · have hz₀ : 1 < ‖z‖ := by
      simpa [mem_closedBall, dist_zero_right, not_le] using hzK
    have hn : 0 < ‖z‖ := by linarith
    let u : ℂ := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    have hzu : z = ‖z‖ • u := by
      change z = ‖z‖ • (‖z‖⁻¹ • z)
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    refine ⟨u, show dist u 0 ≤ 1 by rw [dist_zero_right, hu], ?_⟩
    have hdist : dist z u = ‖z‖ - 1 := by
      calc
        dist z u = ‖‖z‖ • u - u‖ := by
          rw [dist_eq_norm]
          conv_lhs => rw [hzu]
        _ = ‖(‖z‖ - 1) • u‖ := by rw [sub_smul, one_smul]
        _ = ‖z‖ - 1 := by
          rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hz₀), mul_one]
    rw [hdist]
    have hz' : ‖z‖ < 1 + ε := by simpa [mem_ball, dist_zero_right] using hz
    linarith

/-- A compact disk given by an ambient chart, whose projection is
injective, has arbitrarily small open neighborhoods with connected
exterior in the quotient. -/
theorem exists_exposed_projection_disk_neighborhood
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (e : ℂ ≃ₜ ℍ) (W : Set (OrbitSurface Γ)) (hW : IsOpen W)
    (hI : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1))
    (hsub : OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1) ⊆ W) :
    ∃ U : Set (OrbitSurface Γ), IsOpen U ∧ U ⊆ W ∧
      OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1) ⊆ U ∧
      IsPreconnected (U \ (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1))) := by
  let π := OrbitSurface.projection Γ
  let K : Set ℂ := closedBall 0 1
  let P := π '' (e '' K)
  have hπ := OrbitSurface.continuous_projection Γ
  have hπO := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap
  obtain ⟨V, hV, hKV, hIV⟩ := exists_open_projection_injOn_of_compact Γ (e '' K)
    ((isCompact_closedBall _ _).image e.continuous) hI
  let O := e ⁻¹' (V ∩ π ⁻¹' W)
  have hO : IsOpen O := (hV.inter (hW.preimage hπ)).preimage e.continuous
  have hKO : K ⊆ O :=
    fun z hz => ⟨hKV ⟨z, hz, rfl⟩, hsub ⟨e z, ⟨z, hz, rfl⟩, rfl⟩⟩
  obtain ⟨r, hr, hrO⟩ := exists_ball_gt_one_subset_open hO hKO
  let B := ball (0 : ℂ) r
  let U := π '' (e '' B)
  have hKB : K ⊆ B := closedBall_subset_ball hr
  have hPU : P ⊆ U := image_mono (image_mono hKB)
  have hU : IsOpen U := hπO _ (e.isOpenMap _ isOpen_ball)
  have hUW : U ⊆ W := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hrO hz).2
  have hdiff : U \ P = (π ∘ e) '' (B \ K) := by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hn⟩
      exact ⟨z, ⟨hz, fun hzK => hn ⟨e z, ⟨z, hzK, rfl⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨e z, ⟨z, hz.1, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨_, ⟨w, hw, rfl⟩, heq⟩
      have hzw : w = z := e.injective (hIV (hKO hw).1 (hrO hz.1).1 heq)
      exact hz.2 (hzw ▸ hw)
  refine ⟨U, hU, hUW, hPU, ?_⟩
  rw [hdiff]
  exact (isPreconnected_unit_annulus r).image _ (hπ.comp e.continuous).continuousOn

/-- Filling or emptying a disk in the actual quotient removes exactly
the original frontier on the disk. An auxiliary closed set contains the
frontier outside the disk, so its complement gives an exposed shell. -/
theorem remove_exposed_projection_disk_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (μ : Measure (OrbitSurface Γ)) [IsFiniteMeasure μ]
    (e : ℂ ≃ₜ ℍ) (D T : Set (OrbitSurface Γ)) (hD : IsOpen D) (hT : IsClosed T)
    (hI : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1))
    (hDisjoint : Disjoint (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) T)
    (hfront : frontier D ⊆ (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) ∪ T) :
    ∃ E : Set (OrbitSurface Γ), IsOpen E ∧
      frontier E = frontier D \ (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) ∧
      |μ.real E - μ.real D| ≤
        μ.real (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) := by
  let P := OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)
  have hP : IsClosed P := ((isCompact_closedBall _ _).image e.continuous |>.image
    (OrbitSurface.continuous_projection Γ)).isClosed
  obtain ⟨U, hU, hUT, hPU, hconn⟩ := exists_exposed_projection_disk_neighborhood Γ e
    Tᶜ hT.isOpen_compl hI (Set.disjoint_left.mp hDisjoint)
  apply remove_closed_disk_frontier_area μ D P U hD hP hU hPU hconn
  refine Set.disjoint_left.mpr (fun x hx hDx => ?_)
  rcases hfront hDx with hxP | hxT
  · exact hx.2 hxP
  · exact hUT hx.1 hxT

/-- Each connected component of the old frontier that is disjoint from
the disk boundary is either inside the disk or wholly outside it. The
finite union of the outside components is compact. -/
theorem exists_closed_outside_frontier_of_finite_components
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (P : Set X) (hP : IsClosed P) (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ s, IsCompact (A i))
    (hconn : ∀ i ∈ s, IsPreconnected (A i))
    (havoid : ∀ i ∈ s, Disjoint (A i) (frontier P)) :
    ∃ T : Set X, IsClosed T ∧ Disjoint P T ∧ (⋃ i ∈ s, A i) ⊆ P ∪ T := by
  classical
  let outer := s.filter (fun i => Disjoint P (A i))
  let T := ⋃ i ∈ outer, A i
  have hT : IsClosed T :=
    outer.finite_toSet.isClosed_biUnion (fun i hi => (hA i (Finset.mem_filter.mp hi).1).isClosed)
  have hDisj : Disjoint P T := by
    apply Set.disjoint_left.mpr
    intro x hx hT
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hT
    exact Set.disjoint_left.mp (Finset.mem_filter.mp hi).2 hx hxi
  refine ⟨T, hT, hDisj, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  have hCover : A i ⊆ interior P ∪ Pᶜ := by
    intro y hy
    by_cases hyP : y ∈ P
    · left
      by_contra hyInt
      exact Set.disjoint_left.mp (havoid i hi) hy ⟨subset_closure hyP, hyInt⟩
    · exact Or.inr hyP
  have hSep : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr (fun _ hy hyn => hyn (interior_subset hy))
  rcases (hconn i hi).subset_or_subset isOpen_interior hP.isOpen_compl hSep hCover with hin | hout
  · exact Or.inl (interior_subset (hin hxi))
  · have hiOut : i ∈ outer := Finset.mem_filter.mpr ⟨hi, Set.disjoint_left.mpr
      (fun _ hy hyA => hout hyA hy)⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i, hiOut, hxi⟩)

end WP.Spectral.RelativeGeodesic
