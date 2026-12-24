import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWindow

/-! An actual wall contact persists under arclength perturbations of the normal ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)

theorem on_axis (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).re = 0 ↔ numerator A z = 0 := by
  rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_specialLinearGroup_apply, Complex.div_re,
    ← add_div, div_eq_zero_iff]
  have h := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero (A : GL (Fin 2) ℝ) z)
  change 0 < Complex.normSq ((A 1 0 : ℂ) * ↑z + (A 1 1 : ℂ)) at h
  have he (x : ℝ) : algebraMap ℝ ℝ x = x := rfl
  simp only [he, or_iff_left h.ne']
  simp [numerator, polynomial]

theorem passes (A : SL(2, ℝ)) (s t v : ℝ)
    (h₀ : 0 < (A • fermiPoint 0 s).re) (ht : (A • fermiPoint t s).re = 0)
    (ht' : 0 ≤ t) (hv : t < v) : (A • fermiPoint v s).re < 0 := by
  have h₁ : 0 < numerator A (fermiPoint 0 s) :=
    lt_of_le_of_ne (test _ _ h₀.le) (Ne.symm (mt (on_axis _ _).mpr h₀.ne'))
  have h₂ := numerator_fermi A t s
  rw [(on_axis _ _).mp ht, zero_mul] at h₂
  have h₃ : polynomial A (Real.exp s) < 0 := by
    have h : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht'
    by_contra! hh
    linarith [mul_nonneg hh h, mul_pos h₁ (Real.exp_pos (-t))]
  apply (exterior_iff _ _).mpr
  apply lt_of_mul_lt_mul_right _ (Real.cosh_pos v).le
  rw [numerator_fermi, zero_mul]
  linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hv)) h₁,
    mul_lt_mul_of_neg_left (Real.sinh_lt_sinh.mpr hv) h₃]

variable (j : BoundaryWall U)

theorem path_zero_iff (s t : ℝ) :
    ray o ho i s t ∈ j.val ↔
      (((wallFrame U o ho j)⁻¹ * wallFrame U o ho i) • fermiPoint t s).re = 0 := by
  rw [← (wallFrame_spec U o ho j).1, frame_axis_iff, mul_smul, ray]

theorem path_starts (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (hne : i ≠ j) (s : ℝ) :
    0 < (((wallFrame U o ho j)⁻¹ * wallFrame U o ho i) • fermiPoint 0 s).re := by
  have h := ray_begin o ho i s
  apply lt_of_le_of_ne
  · rw [mul_smul]
    exact wall_inside_nonneg U hv o ho j _ (hc.frontier_subset (i.property.choose_spec.2 h))
  intro he
  exact Set.disjoint_left.mp (boundaryWall_disjoint U hb i j hne) h
    ((path_zero_iff o ho i j s 0).mpr he.symm)

theorem path_cont :
    Continuous (fun p : ℝ × ℝ => ((wallFrame U o ho j)⁻¹ • ray o ho i p.1 p.2).re) :=
  UpperHalfPlane.continuous_re.comp ((ray_continuous o ho i).const_smul (wallFrame U o ho j)⁻¹)

private theorem hit_aux {f : ℝ → ℝ} (hf : Continuous f) {v : ℝ}
    (hv : 0 < v) (h₀ : 0 < f 0) (h : f v < 0) : ∃ t ∈ Icc 0 v, f t = 0 :=
  intermediate_value_Icc' hv.le hf.continuousOn ⟨h.le, h₀.le⟩

theorem wall_hit (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (hne : i ≠ j) (s v : ℝ) (hv' : 0 < v)
    (h : ray o ho i s v ∈ wallOutside U o ho j) :
    ∃ t ∈ Icc 0 v, ray o ho i s t ∈ j.val := by
  let f (t : ℝ) := ((wallFrame U o ho j)⁻¹ • ray o ho i s t).re
  have h₀ := path_starts o ho i j hc hv hb hne s
  rw [mul_smul] at h₀
  have hq : Continuous (fun t : ℝ => (s, t)) := by fun_prop
  have hf := (path_cont o ho i j).comp hq
  change f v < 0 at h
  change 0 < f 0 at h₀
  obtain ⟨t, ht, he⟩ := hit_aux hf hv' h₀ h
  refine ⟨t, ht, (path_zero_iff o ho i j s t).mpr ?_⟩
  rw [mul_smul]
  exact he

theorem contact_persists (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (hne : i ≠ j) (s t : ℝ) (ht : 0 ≤ t)
    (h : ray o ho i s t ∈ j.val) (T : ℝ) (hT : T > t) :
    ∀ᶠ u in 𝓝 s, ∃ v < T, event hG o ho i j u v := by
  obtain ⟨r, hr, hr'⟩ := exists_between hT
  have he := passes _ s t r (path_starts o ho i j hc hv hb hne s)
    ((path_zero_iff o ho i j s t).mp h) ht hr
  rw [mul_smul] at he
  have hq : Continuous (fun u : ℝ => (u, r)) := by fun_prop
  have hf := (path_cont o ho i j).comp hq
  filter_upwards [(hf.tendsto s).eventually (gt_mem_nhds he)] with u hu
  obtain ⟨v, hv', h'⟩ := wall_hit o ho i j hc hv hb hne u r (ht.trans_lt hr) hu
  exact ⟨v, hv'.2.trans_lt hr', hne, hv'.1, Or.inl h'⟩

theorem wall_region (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (hne : i ≠ j) (s : ℝ) :
    (∃ t, 0 ≤ t ∧ ray o ho i s t ∈ j.val) ↔ s ∈ shadow o ho i j := by
  constructor
  · rintro ⟨t, ht, h⟩
    have he := passes _ s t (t + 1) (path_starts o ho i j hc hv hb hne s)
      ((path_zero_iff o ho i j s t).mp h) ht (by linarith)
    rw [mul_smul] at he
    exact shadow_mem o ho i j hc hv (by linarith : 0 < t + 1) he
  intro h
  obtain ⟨v, hv', h'⟩ := ((eventually_gt_atTop (0 : ℝ)).and (shadow_end o ho i j h)).exists
  obtain ⟨t, ht, ht'⟩ := wall_hit o ho i j hc hv hb hne s v hv' h'
  exact ⟨t, ht.1, ht'⟩

end WP.Geometry.HyperbolicGaps.Normal
