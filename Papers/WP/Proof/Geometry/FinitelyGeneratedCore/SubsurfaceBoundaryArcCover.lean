import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.SubsurfaceBoundaryComponents

/-! A finite family of literal embedded interval charts for the compact frontier. -/

noncomputable section

universe u

open Set Metric Topology

namespace WP.V5.Stage1.FGCore

private theorem boundary_point_has_embedded_interval {X : Type u} [TopologicalSpace X]
    {K : Set X} (q : frontier K) (e : OpenPartialHomeomorph X ℂ)
    (hqe : q.val ∈ e.source) (heq : e q.val = 0)
    (hK : ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    ∃ a : C(unitInterval,frontier K), Function.Injective a ∧
      IsOpen (a '' Ioo (0 : unitInterval) 1) ∧ q ∈ a '' Ioo (0 : unitInterval) 1 := by
  have hI : e.IsImage K {z : ℂ | 0 ≤ z.im} := fun y hy => (hK y hy).symm
  have hB := hI.frontier
  rw [complex_halfplane_frontier] at hB
  have h0 : 0 ∈ e.target := heq ▸ e.map_source hqe
  obtain ⟨R,hR,hSub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h0)
  let ε := R / 2
  have hε : 0 < ε := half_pos hR
  let w (t : unitInterval) : ℂ := (ε * (2 * t.val - 1) : ℝ)
  have hw (t : unitInterval) : w t ∈ ball (0 : ℂ) R := by
    rw [mem_ball,dist_zero_right]
    change ‖((ε * (2*t.val-1) : ℝ) : ℂ)‖ < R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have hRε : R = 2 * ε := by dsimp [ε]; ring
    constructor <;> nlinarith only [t.property.1,t.property.2,hR,hRε,
      mul_nonneg hε.le t.property.1,mul_nonneg hε.le (sub_nonneg.mpr t.property.2)]
  have hwT (t : unitInterval) : w t ∈ e.target := hSub (hw t)
  have hCont : Continuous w := by
    change Continuous (fun t : unitInterval => ((ε * (2 * t.val - 1) : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp <| continuous_const.mul
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hwInj : Function.Injective w := by
    intro s t h
    apply Subtype.ext
    have he := Complex.ofReal_injective h
    change ε * (2 * s.val - 1) = ε * (2 * t.val - 1) at he
    apply (mul_left_cancel₀ hε.ne') at he
    linarith
  have hInB (t : unitInterval) : e.symm (w t) ∈ frontier K :=
    (hB.symm_apply_mem_iff (hwT t)).mpr (Complex.ofReal_im _)
  let a : C(unitInterval,frontier K) := ⟨fun t => ⟨e.symm (w t),hInB t⟩,
    (e.continuousOn_symm.comp_continuous hCont hwT).subtype_mk _⟩
  have haInj : Function.Injective a := by
    intro s t he
    apply hwInj
    have hEq := congrArg Subtype.val he
    change e.symm (w s) = e.symm (w t) at hEq
    exact e.symm.injOn (hwT s) (hwT t) hEq
  let W := e.source ∩ e ⁻¹' ball (0 : ℂ) ε
  have hWA : a '' Ioo (0 : unitInterval) 1 = (Subtype.val : frontier K → X) ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨e.map_target (hwT t),?_⟩
      change e (e.symm (w t)) ∈ ball (0 : ℂ) ε
      rw [e.right_inv (hwT t),mem_ball,dist_zero_right]
      change ‖((ε * (2 * t.val - 1) : ℝ) : ℂ)‖ < ε
      rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
      have ht0 : 0 < t.val := ht.1
      have ht1 : t.val < 1 := ht.2
      exact ⟨by nlinarith only [mul_pos hε ht0],
        by nlinarith only [mul_pos hε (sub_pos.mpr ht1)]⟩
    · intro hy
      have hyS : y.val ∈ e.source := hy.1
      have hy0 : (e y.val).im = 0 := (hB.apply_mem_iff hyS).mpr y.property
      have hyBall : e y.val ∈ ball (0 : ℂ) ε := hy.2
      have hyReal : ((e y.val).re : ℂ) = e y.val :=
        Complex.ext (by simp) (by simpa using hy0.symm)
      rw [←hyReal,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt] at hyBall
      let s : ℝ := ((e y.val).re / ε + 1) / 2
      have hs : 0 < s ∧ s < 1 := by
        have h₁ := (lt_div_iff₀ hε).mpr (show (-1:ℝ)*ε < (e y.val).re by linarith [hyBall.1])
        have h₂ := (div_lt_iff₀ hε).mpr (show (e y.val).re < 1*ε by linarith [hyBall.2])
        dsimp [s]
        exact ⟨by linarith,by linarith⟩
      let t : unitInterval := ⟨s,hs.1.le,hs.2.le⟩
      have ht : t ∈ Ioo (0 : unitInterval) 1 := hs
      have hReal : ε * (2 * t.val - 1) = (e y.val).re := by
        dsimp [t,s]
        field_simp [hε.ne']
        <;> ring
      have hwEq : w t = e y.val := by
        change ((ε * (2 * t.val - 1) : ℝ) : ℂ) = _
        rwa [hReal]
      refine ⟨t,ht,Subtype.ext ?_⟩
      change e.symm (w t) = y.val
      rw [hwEq,e.left_inv hyS]
  refine ⟨a,haInj,?_ ,?_⟩
  · rw [hWA]
    exact (e.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  · rw [hWA]
    refine ⟨hqe,?_⟩
    change e q.val ∈ ball (0 : ℂ) ε
    rw [heq]
    exact mem_ball_self hε

/-- The actual compact frontier is covered by interiors of finitely many
literal embedded intervals. The arcs and their open interiors have the
same original subset topology. -/
theorem finite_embedded_arc_cover_of_compact_halfplane_charts {X : Type u} [TopologicalSpace X]
    [T2Space X] (K : Set X) (hK : IsCompact K)
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph X ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    ∃ (ι : Type u) (_ : Finite ι) (a : ι → C(unitInterval,frontier K)),
      (∀ i, Function.Injective (a i) ∧ IsOpen (a i '' Ioo (0 : unitInterval) 1)) ∧
      ⋃ i, a i '' Ioo (0 : unitInterval) 1 = univ := by
  classical
  let B := frontier K
  have hBC : IsCompact B := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  let : CompactSpace B := isCompact_iff_compactSpace.mp hBC
  have hArc (q : B) : ∃ a : C(unitInterval,B), Function.Injective a ∧
      IsOpen (a '' Ioo (0 : unitInterval) 1) ∧ q ∈ a '' Ioo (0 : unitInterval) 1 := by
    obtain ⟨e,he,heq,hMem⟩ := hCharts q q.property
    exact boundary_point_has_embedded_interval q e he heq hMem
  choose a hInj hOpen hMem using hArc
  have hCover : (univ : Set B) ⊆ ⋃ q : B, a q '' Ioo (0 : unitInterval) 1 :=
    fun q _ => mem_iUnion.mpr ⟨q,hMem q⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover
    (fun q : B => a q '' Ioo (0 : unitInterval) 1) hOpen hCover
  refine ⟨↥T,inferInstance,fun i => a i.val,fun i => ⟨hInj i.val,hOpen i.val⟩,?_⟩
  apply eq_univ_of_forall
  intro q
  obtain ⟨i,hi,hMem⟩ := mem_iUnion₂.mp (hT (mem_univ q))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hMem⟩

end WP.V5.Stage1.FGCore
