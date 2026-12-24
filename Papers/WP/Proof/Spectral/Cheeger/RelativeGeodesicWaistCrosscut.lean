import Papers.WP.Proof.Topology.Crosscut.ConvexRegionCrossing
import Vendor.PlanarJordan.Schoenflies.JordanClosed

/-! The lift of an embedded returning arc in a half-collar has
waist displacement strictly less than one period. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric unitInterval Schoenflies

private theorem isArcBetween_range (p : C(unitInterval, Plane)) (hp : Function.Injective p) :
    IsArcBetween (range p) (p 0) (p 1) := by
  let q := projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨p ∘ q, (p.continuous.comp continuous_projIcc).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy h
    have he := congrArg Subtype.val (hp h)
    simpa only [q, projIcc_of_mem zero_le_one hx, projIcc_of_mem zero_le_one hy] using he
  · ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨q t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, by
        simp only [Function.comp_apply, q, projIcc_of_mem zero_le_one t.property]⟩
  · simp [q]
  · simp [q]

private theorem jordan_inside_subset_upper {J : Set Plane} (hJ : IsSeparating J)
    (hAbove : ∀ x ∈ J, 0 ≤ x 1) : inside J ⊆ {x | 0 < x 1} := by
  intro x hx
  change 0 < x 1
  by_contra! hx1
  let R : Set Plane := {y | y 0 = x 0} ∩ {y | y 1 ≤ x 1}
  have hConv : Convex ℝ R :=
    (convex_hyperplane (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear (x 0)).inter
      (convex_halfSpace_le (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear (x 1))
  have hR : R ⊆ Jᶜ := by
    intro y hy hyJ
    have hy1 : y 1 = x 1 := le_antisymm hy.2 (hx1.trans (hAbove y hyJ))
    have hyx : y = x := by
      ext i
      fin_cases i
      · exact hy.1
      · exact hy1
    exact hx.1 (hyx ▸ hyJ)
  have hSub : R ⊆ inside J := by
    rw [← hJ.connectedComponentIn_eq_inside hx]
    exact hConv.isPreconnected.subset_connectedComponentIn
      (show x ∈ R from ⟨rfl, by exact le_rfl (a := x 1)⟩) hR
  obtain ⟨B, hB⟩ := hJ.isBounded_inside.exists_norm_le
  let y := Plane.mk (x 0) (min (x 1) (-|B| - 1))
  have hyR : y ∈ R := ⟨rfl, by change min (x 1) (-|B| - 1) ≤ x 1; exact min_le_left _ _⟩
  have hyBound := hB y (hSub hyR)
  have hycoord : |y 1| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y (1 : Fin 2))
  have hyneg : y 1 ≤ -|B| - 1 := min_le_right _ _
  rw [abs_of_nonpos (hyneg.trans (by linarith [abs_nonneg B]))] at hycoord
  linarith [le_abs_self B]

private theorem segment_on_waist {x y : Plane} (hx : x 1 = 0) (hy : y 1 = 0)
    (hxy : x 0 ≤ y 0) (z : Plane) (hz : z ∈ segment ℝ x y) :
    z 1 = 0 ∧ x 0 ≤ z 0 ∧ z 0 ≤ y 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy, mul_zero, add_zero]
  constructor
  · trivial
  constructor
  · linarith [mul_nonneg hb (sub_nonneg.mpr hxy), congrArg (fun c : ℝ => c * x 0) hab]
  · linarith [mul_nonneg ha (sub_nonneg.mpr hxy), congrArg (fun c : ℝ => c * y 0) hab]

/-- A lift of a returning embedded cuff arc cannot have increasing
endpoint displacement of one period or more. The neighboring translate
would intersect it, by Jordan separation in the half-plane. -/
theorem waist_lift_displacement_lt_period (p : C(unitInterval, Plane))
    (hp : Function.Injective p) (hp₀ : p 0 1 = 0) (hp₁ : p 1 1 = 0)
    (hInterior : ∀ t ∈ Ioo (0 : unitInterval) 1, 0 < p t 1)
    {period : ℝ} (hPeriod : 0 < period)
    (hDisjoint : Disjoint (range p) (range (fun t => p t + Plane.mk period 0))) :
    p 1 0 - p 0 0 < period := by
  by_contra! hLarge
  let q : C(unitInterval, Plane) := ⟨fun t => p t + Plane.mk period 0,
    p.continuous.add continuous_const⟩
  have hpOrder : p 0 0 < p 1 0 := by linarith
  have hqOrder : q 0 0 < p 1 0 := by
    have hle : q 0 0 ≤ p 1 0 := by
      change p 0 0 + period ≤ p 1 0
      linarith
    refine lt_of_le_of_ne hle ?_
    intro he
    have he' : q 0 = p 1 := by
      ext i
      fin_cases i
      · exact he
      · change p 0 1 + 0 = p 1 1
        simp [hp₀, hp₁]
    exact Set.disjoint_left.mp hDisjoint (mem_range_self (f := p) 1)
      ⟨0, he'⟩
  let A := segment ℝ (p 0) (p 1)
  have hA : IsArcBetween A (p 0) (p 1) :=
    isArcBetween_segment (fun e => hpOrder.ne (congrArg (fun x : Plane => x 0) e))
  have hMeet : ∀ z ∈ A, z ∈ range p → z = p 0 ∨ z = p 1 := by
    rintro _ hz ⟨t, rfl⟩
    by_cases hzero : t = 0
    · exact Or.inl (congrArg p hzero)
    by_cases hone : t = 1
    · exact Or.inr (congrArg p hone)
    have ht : t ∈ Ioo (0 : unitInterval) 1 := ⟨
      lt_of_le_of_ne t.property.1 (fun e => hzero e.symm),
      lt_of_le_of_ne t.property.2 hone⟩
    exact ((hInterior t ht).ne' (segment_on_waist hp₀ hp₁ hpOrder.le _ hz).1).elim
  let J := A ∪ range p
  have hJ : IsSeparating J := jordan_curve_theorem (isJordanCurve_union hA
    (isArcBetween_range p hp) hMeet)
  have hAbove : ∀ x ∈ J, 0 ≤ x 1 := by
    rintro x (hx | ⟨t, rfl⟩)
    · rw [(segment_on_waist hp₀ hp₁ hpOrder.le _ hx).1]
    · by_cases hzero : t = 0
      · rw [hzero, hp₀]
      by_cases hone : t = 1
      · rw [hone, hp₁]
      exact (hInterior t ⟨lt_of_le_of_ne t.property.1 (fun e => hzero e.symm),
        lt_of_le_of_ne t.property.2 hone⟩).le
  let U : Set Plane := {x | 0 < x 1}
  have hUp : Convex ℝ U :=
    convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.isLinear 0
  have hFirst : q 0 ∈ A := by
    have hq0 : q 0 1 = 0 := by change p 0 1 + 0 = 0; simp [hp₀]
    let t := period / (p 1 0 - p 0 0)
    have hden : 0 < p 1 0 - p 0 0 := sub_pos.mpr hpOrder
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos hPeriod hden).le, (div_le_one hden).mpr hLarge⟩
    have heq : AffineMap.lineMap (p 0) (p 1) t = q 0 := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      fin_cases i
      · change (1 - t) * p 0 0 + t * p 1 0 = p 0 0 + period
        dsimp [t]
        field_simp
        ring
      · change (1 - t) * p 0 1 + t * p 1 1 = q 0 1
        simp [hp₀, hp₁, hq0]
    exact heq ▸ lineMap_mem_segment ℝ _ _ ht
  have hLast : q 1 ∉ closure (inside J) := by
    rw [closure_eq_self_union_frontier, hJ.frontier_inside]
    rintro (hi | hqJ)
    · have := jordan_inside_subset_upper hJ hAbove hi
      change 0 < p 1 1 + 0 at this
      simp [hp₁] at this
    · rcases hqJ with ha | hqP
      · have hh := (segment_on_waist hp₀ hp₁ hpOrder.le _ ha).2.2
        change p 1 0 + period ≤ p 1 0 at hh
        linarith
      · exact Set.disjoint_left.mp hDisjoint hqP ⟨1, rfl⟩
  have hFirstCl : q 0 ∈ closure (inside J) :=
    frontier_subset_closure (hJ.frontier_inside.symm ▸ (Or.inl hFirst : q 0 ∈ J))
  have hq0P : q 0 ∉ range p := fun h => Set.disjoint_left.mp hDisjoint h ⟨0, rfl⟩
  have hFront : frontier (inside J) ⊆ Uᶜ ∪ range p := by
    rw [hJ.frontier_inside]
    rintro z (hz | hz)
    · exact Or.inl (fun hp => by
        have hzero := (segment_on_waist hp₀ hp₁ hpOrder.le _ hz).1
        change 0 < z 1 at hp
        rw [hzero] at hp
        exact (lt_irrefl _ hp))
    · exact Or.inr hz
  obtain ⟨t, _, ht⟩ := WP.Topology.DiskCrosscut.convex_region_crossing q hUp
    hJ.isOpen_inside (jordan_inside_subset_upper hJ hAbove)
    (isCompact_range p.continuous).isClosed hFront (fun t ht => by
      change 0 < p t 1 + 0
      simpa using hInterior t ht)
    hFirstCl hq0P hLast
  exact Set.disjoint_left.mp hDisjoint ht ⟨t, rfl⟩

end WP.Spectral.RelativeGeodesic
