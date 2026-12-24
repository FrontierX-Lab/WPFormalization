import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses
import Papers.WP.Proof.Geometry.HyperbolicPeriodicDiskCurves
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveLoopMinimum
import Papers.WP.Proof.Topology.Crosscut.UnitDiskContinuousCrossing

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Topology.DiskCrosscut WP.Topology.LineDiskCompactification
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.LeafNeighborhood

/-- Either signed point on a normalized old axis is witnessed by an ideal
endpoint with the same strict sign. The formula is in the actual Cayley disk. -/
private theorem signed_axis_endpoint_of_point (P : SL(2, ℝ)) (t : unitInterval)
    (s : ℝ) (hs : s * (axisCurve P t).im > 0) :
    ∃ e : unitInterval, (e = 0 ∨ e = 1) ∧ s * (axisCurve P e).im > 0 := by
  by_contra hn
  push Not at hn
  have hb := hn 0 (Or.inl rfl)
  have ha := hn 1 (Or.inr rfl)
  have hd₀ : 0 < P 0 1 ^ 2 + P 1 1 ^ 2 := by
    have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero P 0)
    simpa [axisDenominator, Complex.normSq_apply, pow_two] using hd
  have hd₁ : 0 < P 0 0 ^ 2 + P 1 0 ^ 2 := by
    have hd := Complex.normSq_pos.mpr (axisDenominator_ne_zero P 1)
    simpa [axisDenominator, Complex.normSq_apply, pow_two, add_comm] using hd
  rw [axisCurve_zero_im, ← mul_div_assoc] at hb
  rw [axisCurve_one_im, ← mul_div_assoc] at ha
  have hB : s * (-2 * (P 0 1 * P 1 1)) ≤ 0 := by simpa using (div_le_iff₀ hd₀).mp hb
  have hA : s * (-2 * (P 0 0 * P 1 0)) ≤ 0 := by simpa using (div_le_iff₀ hd₁).mp ha
  rw [axisCurve_im, ← mul_div_assoc] at hs
  have hds := Complex.normSq_pos.mpr (axisDenominator_ne_zero P t)
  have hPos := (div_pos_iff_of_pos_right hds).mp hs
  have h1 := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg (t : ℝ))
  have h0 := mul_nonpos_of_nonpos_of_nonneg hB (sq_nonneg (1 - (t : ℝ)))
  exact (not_le_of_gt hPos) (by nlinarith only [h0,h1])


open Axial FiniteCut WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.FirstExteriorArc

private theorem cayley_im_re (z : ℍ) :
    (cayley z).im = -2 * z.re / Complex.normSq ((z : ℂ) + Complex.I) := by
  simp only [cayley, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, sub_zero, add_zero]
  ring

/-- An interior crossing with the normalized new axis separates the two
old arc endpoints in the same Cayley disk. -/
private theorem opposite_sides_of_cut_arc_crossing
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ t : ℝ) (ht : t ∈ Ioo 0 ℓ)
    (hmeet : a t ∈ range axis) (h0 : a 0 ∉ range axis) (hℓ : a ℓ ∉ range axis) :
    (cayley (a 0)).im * (cayley (a ℓ)).im < 0 := by
  have hL := ht.1.trans ht.2
  have hSeg := metric_between_mem_klein_segment (a 0) (a ℓ) (a t)
    (isometric_triangle_eq a ha 0 t ℓ (by
      rw [uIcc_of_le hL.le]
      exact ⟨ht.1.le,ht.2.le⟩))
  have hMid : klein (a t) ∈ openSegment ℝ (klein (a 0)) (klein (a ℓ)) :=
    mem_openSegment_of_ne_left_right
      (fun he => ht.1.ne' (ha.injective (klein_injective he.symm)))
      (fun he => ht.2.ne (ha.injective (klein_injective he.symm))) hSeg
  obtain ⟨α,β,hα,hβ,_,hPoint⟩ := hMid
  have hRe := congrArg Complex.re hPoint
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at hRe
  have hMeetRe := (Axial.Uniqueness.mem_range_axis_iff _).mp hmeet
  have hLeft : (a 0).re ≠ 0 := fun h => h0 ((Axial.Uniqueness.mem_range_axis_iff _).mpr h)
  have hRight : (a ℓ).re ≠ 0 := fun h => hℓ ((Axial.Uniqueness.mem_range_axis_iff _).mpr h)
  change α * (2 * (a 0).re / kleinDenom (a 0)) +
    β * (2 * (a ℓ).re / kleinDenom (a ℓ)) = 2 * (a t).re / kleinDenom (a t) at hRe
  rw [hMeetRe, mul_zero, zero_div] at hRe
  have hDen0 := kleinDenom_pos (a 0)
  have hDen1 := kleinDenom_pos (a ℓ)
  have hD0 := Complex.normSq_pos.mpr (cayley_denominator_ne_zero (a 0))
  have hD1 := Complex.normSq_pos.mpr (cayley_denominator_ne_zero (a ℓ))
  rcases lt_or_gt_of_ne hLeft with hLeft | hLeft
  · have hC0 : α * (2 * (a 0).re / kleinDenom (a 0)) < 0 :=
      mul_neg_of_pos_of_neg hα (div_neg_of_neg_of_pos (by linarith only [hLeft]) hDen0)
    have hC1 : 0 < β * (2 * (a ℓ).re / kleinDenom (a ℓ)) := by linarith
    have hRight := (div_pos_iff_of_pos_right hDen1).mp ((mul_pos_iff_of_pos_left hβ).mp hC1)
    rw [cayley_im_re, cayley_im_re]
    exact mul_neg_of_pos_of_neg (div_pos (by linarith) hD0)
      (div_neg_of_neg_of_pos (by linarith) hD1)
  · have hC0 : 0 < α * (2 * (a 0).re / kleinDenom (a 0)) :=
      mul_pos hα (div_pos (by linarith only [hLeft]) hDen0)
    have hC1 : β * (2 * (a ℓ).re / kleinDenom (a ℓ)) < 0 := by linarith
    have hDiv : 2 * (a ℓ).re / kleinDenom (a ℓ) < 0 := by
      by_contra h
      exact (not_le_of_gt hC1) (mul_nonneg hβ.le (le_of_not_gt h))
    have hRight := (div_lt_iff₀ hDen1).mp hDiv
    rw [cayley_im_re, cayley_im_re]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hD0)
      (div_pos (by linarith) hD1)

private def interp (u v t : unitInterval) : unitInterval :=
  ⟨(1-(t:ℝ))*(u:ℝ)+(t:ℝ)*(v:ℝ),by
    have ht0 := t.property.1
    have ht1 := t.property.2
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) u.property.1) (mul_nonneg ht0 v.property.1)
    · have h₀ := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr ht1)
      have h₁ := mul_le_mul_of_nonneg_left v.property.2 ht0
      linarith⟩

private theorem interp_mem_open (u v s : unitInterval)
    (hv : v ∈ Ioo (0 : unitInterval) 1) (hs : s ≠ 0) :
    interp u v s ∈ Ioo (0 : unitInterval) 1 := by
  have hp : 0 < (s : ℝ) := (unitInterval.pos_iff_ne_zero).2 hs
  have hq := sub_nonneg.mpr s.property.2
  change 0 < (1-(s:ℝ))*(u:ℝ)+(s:ℝ)*(v:ℝ) ∧
    (1-(s:ℝ))*(u:ℝ)+(s:ℝ)*(v:ℝ) < 1
  constructor
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hq u.property.1) (mul_pos hp hv.1)
  · have hlo := mul_le_mul_of_nonneg_left u.property.2 hq
    have hhi : (s:ℝ)*(v:ℝ) < (s:ℝ)*1 := mul_lt_mul_of_pos_left hv.2 hp
    linarith

private def axisRay (P : SL(2,ℝ)) (u v : unitInterval) : Path (axisCurve P u) (axisCurve P v) where
  toContinuousMap :=
    ⟨fun t => axisCurve P (interp u v t), (continuous_axisCurve P).comp
      (Continuous.subtype_mk (by
        change Continuous (fun t : unitInterval => (1-(t:ℝ))*(u:ℝ)+(t:ℝ)*(v:ℝ))
        fun_prop) _)⟩
  source' := congrArg (axisCurve P) (Subtype.ext (by simp [interp]))
  target' := congrArg (axisCurve P) (Subtype.ext (by simp [interp]))

private theorem axisRay_mem (P : SL(2,ℝ)) (u v : unitInterval)
    (hv : v ∈ Ioo (0 : unitInterval) 1) (t : unitInterval) (ht : t ≠ 0) :
    ∃ x ∈ range (conjugateAxis P), axisRay P u v t = cayley x := by
  have hInt := interp_mem_open u v t hv ht
  refine ⟨P • verticalPoint (interp u v t) hInt, ?_, axisCurve_eq_cayley P _ hInt⟩
  rw [verticalPoint_eq_axis]
  exact mem_range_self (f := conjugateAxis P) _

private def actualArcPath (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) :
    Path (cayley (a 0)) (cayley (a ℓ)) where
  toContinuousMap := ⟨fun t => cayley (a (ℓ*t.val)), continuous_cayley.comp
    (ha.comp (continuous_const.mul continuous_subtype_val))⟩
  source' := by simp
  target' := by simp

/-- Attach two actual waist rays to the actual connecting or returning arc
to reach the ideal disk endpoints without introducing any interior points
outside the whole old lines and the arc. -/
private theorem actual_arc_with_waist_rays
    (P Q : SL(2,ℝ)) (u v e f : unitInterval)
    (hu : u ∈ Ioo (0 : unitInterval) 1) (hv : v ∈ Ioo (0 : unitInterval) 1)
    (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : axisCurve P u = cayley (a 0)) (h₁ : axisCurve Q v = cayley (a ℓ)) :
    ∃ b : C(unitInterval,ℂ), b 0 = axisCurve P e ∧ b 1 = axisCurve Q f ∧
      ∀ t ∈ Ioo (0 : unitInterval) 1,
        ∃ x ∈ range (conjugateAxis P) ∪ range (conjugateAxis Q) ∪ a '' Icc 0 ℓ,
          b t = cayley x := by
  let L : Path (axisCurve P e) (cayley (a 0)) := (axisRay P e u).cast rfl h₀.symm
  let M := actualArcPath a ha ℓ
  let R : Path (cayley (a ℓ)) (axisCurve Q f) := (axisRay Q f v).symm.cast h₁.symm rfl
  refine ⟨(L.trans (M.trans R)).toContinuousMap, (L.trans _).source, (L.trans _).target, ?_⟩
  intro t ht
  have htPos : 0 < (t:ℝ) := ht.1
  change (∃ x ∈ _, (L.trans (M.trans R)) t = cayley x)
  rw [Path.trans_apply]
  split_ifs with ht₀
  · have hne : (⟨2*(t:ℝ),by constructor <;> linarith only [htPos,ht₀]⟩ : unitInterval) ≠ 0 :=
      fun he => by have h := congrArg Subtype.val he; change 2*(t:ℝ)=0 at h; linarith only [h,htPos]
    obtain ⟨x,hx,he⟩ := axisRay_mem P e u hu _ hne
    exact ⟨x,Or.inl (Or.inl hx),he⟩
  · rw [Path.trans_apply]
    split_ifs with ht₁
    · refine ⟨a (ℓ * (2 * (2 * (t:ℝ) - 1))), Or.inr ⟨_, ?_,rfl⟩,rfl⟩
      constructor
      · exact mul_nonneg hℓ.le (by linarith)
      · have hupper : 2 * (2 * (t:ℝ) - 1) ≤ 1 := by linarith only [ht₁]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hupper hℓ.le
    · let s : unitInterval := ⟨2*(2*(t:ℝ)-1)-1,by
        constructor
        · linarith
        · have hh : (t:ℝ)<1 := ht.2
          linarith only [hh]⟩
      have hs : unitInterval.symm s ≠ 0 := by
        intro he
        have h := congrArg Subtype.val he
        change 1-(2*(2*(t:ℝ)-1)-1)=0 at h
        have hh : (t:ℝ)<1 := ht.2
        linarith only [h,hh]
      obtain ⟨x,hx,he⟩ := axisRay_mem Q f v hv (unitInterval.symm s) hs
      exact ⟨x,Or.inl (Or.inr hx),he⟩

open Axial.Classification

/-- The emerging new axis may not cut the arc if an actual periodic
representative of that axis avoids the old waist lifts and the arc.
This applies to a lift of the pre-tightening regular-neighborhood frontier. -/
private theorem arc_avoids_axis_of_periodic_frontier
    (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ,ℍ)) (hG : ∀ t : ℝ, G (t+1) = A • G t)
    (P Q : SL(2,ℝ)) (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ range (conjugateAxis P)) (h₁ : a ℓ ∈ range (conjugateAxis Q))
    (hOld₀ : Disjoint (range (conjugateAxis P)) (range (hyperbolicAxis A hA)))
    (hOld₁ : Disjoint (range (conjugateAxis Q)) (range (hyperbolicAxis A hA)))
    (hDis : Disjoint (range G)
      (range (conjugateAxis P) ∪ range (conjugateAxis Q) ∪ a '' Icc 0 ℓ)) :
    ∀ t ∈ Ioo 0 ℓ, a t ∉ range (hyperbolicAxis A hA) := by
  intro t ht hmeet
  let B := conjugator A hA
  let S := B⁻¹
  let a' : ℝ → ℍ := fun s => S • a s
  let P' := S * P
  let Q' := S * Q
  have ha' : Isometry a' := (isometry_smul ℍ S).comp ha
  have hOldLeft (r : ℝ) : a' r ∈ range axis → a r ∈ range (hyperbolicAxis A hA) := by
    rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    simpa only [hyperbolicAxis,conjugateAxis,B,S,a',smul_inv_smul] using
      congrArg (fun x : ℍ => B • x) hv
  have hCross : a' t ∈ range axis := by
    obtain ⟨v,hv⟩ := hmeet
    refine ⟨v,?_⟩
    simpa only [hyperbolicAxis,conjugateAxis,B,S,a',inv_smul_smul] using
      congrArg (fun x : ℍ => S • x) hv
  have ha₀ (r : ℝ) (hr : r = 0) : a' r ∉ range axis := by
    subst r
    exact fun h => Set.disjoint_left.mp hOld₀ h₀ (hOldLeft 0 h)
  have ha₁ : a' ℓ ∉ range axis :=
    fun h => Set.disjoint_left.mp hOld₁ h₁ (hOldLeft ℓ h)
  have hOpp := opposite_sides_of_cut_arc_crossing a' ha' ℓ t ht hCross (ha₀ 0 rfl) ha₁
  obtain ⟨x,hx⟩ := h₀
  obtain ⟨y,hy⟩ := h₁
  obtain ⟨u,hu,huAxis⟩ := exists_verticalParameter x
  obtain ⟨v,hv,hvAxis⟩ := exists_verticalParameter y
  have huCayley : axisCurve P' u = cayley (a' 0) := by
    rw [axisCurve_eq_cayley P' u hu,huAxis]
    rw [show P' = S * P from rfl, mul_smul]
    change cayley (S • conjugateAxis P x) = cayley (S • a 0)
    rw [hx]
  have hvCayley : axisCurve Q' v = cayley (a' ℓ) := by
    rw [axisCurve_eq_cayley Q' v hv,hvAxis]
    rw [show Q' = S * Q from rfl, mul_smul]
    change cayley (S • conjugateAxis Q y) = cayley (S • a ℓ)
    rw [hy]
  let s₀ := (cayley (a' 0)).im
  let s₁ := (cayley (a' ℓ)).im
  have hS : s₀ * s₁ < 0 := hOpp
  have hS₀ : s₀ ≠ 0 := fun he => (ne_of_lt hS) (by rw [he,zero_mul])
  have hS₁ : s₁ ≠ 0 := fun he => (ne_of_lt hS) (by rw [he,mul_zero])
  obtain ⟨e,he,heSign⟩ := signed_axis_endpoint_of_point P' u s₀ (by
    rw [huCayley]
    change 0 < s₀*s₀
    simpa only [pow_two] using sq_pos_of_ne_zero hS₀)
  obtain ⟨f,hf,hfSign⟩ := signed_axis_endpoint_of_point Q' v s₁ (by
    rw [hvCayley]
    change 0 < s₁*s₁
    simpa only [pow_two] using sq_pos_of_ne_zero hS₁)
  have hSigns : (axisCurve P' e).im * (axisCurve Q' f).im < 0 := by
    by_contra h
    have hM := mul_nonpos_of_nonpos_of_nonneg hS.le (le_of_not_gt h)
    have hPos := mul_pos heSign hfSign
    linarith only [show s₀*s₁*((axisCurve P' e).im*(axisCurve Q' f).im) =
      (s₀*(axisCurve P' e).im)*(s₁*(axisCurve Q' f).im) by ring,hM,hPos]
  obtain ⟨v,hv₀,hv₁,hvPath⟩ :=
    actual_arc_with_waist_rays P' Q' u v e f hu hv a' ha'.continuous ℓ hℓ huCayley hvCayley
  let g := periodicDiskCurve A hA G 1
  have gbot : Tendsto g atBot (𝓝 (-1 : ℂ)) := by
    simpa only [axisCurve_identity, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      mul_zero, Complex.ofReal_zero, zero_sub] using periodicDiskCurve_atBot A hA G 1 hG
  have gtop : Tendsto g atTop (𝓝 (1 : ℂ)) := by
    have h := periodicDiskCurve_atTop A hA G 1 hG
    norm_num [axisCurve_identity] at h
    exact h
  let u := intervalCurveBetween g (-1) 1 gbot gtop
  have huInt (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1) : ‖u s‖ < 1 := by
    rw [intervalCurveBetween_on_interior _ _ _ _ _ s hs]
    exact periodicDiskCurve_norm_lt_one A hA G 1 _
  have hvInt (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1) : ‖v s‖ < 1 := by
    obtain ⟨z,_,hz⟩ := hvPath s hs
    rw [hz]
    exact cayley_norm_lt_one z
  obtain ⟨s,hs,r,hr,heq⟩ := unitDisk_continuous_crossing u v (by simp [u]) (by simp [u])
    huInt hvInt (hv₀.symm ▸ axisCurve_norm_eq_one_of_endpoint P' e he)
    (hv₁.symm ▸ axisCurve_norm_eq_one_of_endpoint Q' f hf) (hv₀.symm ▸ hv₁.symm ▸ hSigns)
  obtain ⟨z,hz,hC⟩ := hvPath r hr
  let w := G (lineParameter s.val)
  have hzw : S • w = z := by
    apply cayleyHomeomorph.injective
    apply Subtype.ext
    change cayley (S • w) = cayley z
    have h := (intervalCurveBetween_on_interior g (-1) 1 gbot gtop s hs).symm.trans
      (heq.trans hC)
    simpa only [g,w,periodicDiskCurve,ContinuousMap.coe_mk,normalizedCurve,B,S,one_smul] using h
  apply (Set.disjoint_left.mp hDis) (mem_range_self (f := G) (lineParameter s.val))
  rcases hz with (hz | hz) | hz
  · obtain ⟨r,hr⟩ := hz
    refine Or.inl (Or.inl ⟨r,?_⟩)
    apply (isometry_smul ℍ S).injective
    simpa only [P',conjugateAxis,mul_smul] using hr.trans hzw.symm
  · obtain ⟨r,hr⟩ := hz
    refine Or.inl (Or.inr ⟨r,?_⟩)
    apply (isometry_smul ℍ S).injective
    simpa only [Q',conjugateAxis,mul_smul] using hr.trans hzw.symm
  · obtain ⟨r,hr,hz⟩ := hz
    refine Or.inr ⟨r,hr,?_⟩
    exact (isometry_smul ℍ S).injective (hz.trans hzw.symm)

open PrimitiveAxisBridge Axial.PrimitiveRoots FreeLoops WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

omit [DiscreteTopology ↥Γ] in
private theorem lifted_waist_frame (c : Classes.Primitive Γ) (x : ℍ)
    (hx : π x ∈ Classes.trace Γ c) :
    ∃ P : SL(2,ℝ), x ∈ range (conjugateAxis P) ∧
      π '' range (conjugateAxis P) = Classes.trace Γ c := by
  obtain ⟨p,⟨t,rfl⟩,hp⟩ := hx
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hp
  refine ⟨liftFrame Γ c δ, ?_, ?_⟩
  · rw [← axisLift_eq_normalized]
    exact (mem_axisLift Γ c δ x).mpr ⟨t,hδ⟩
  · rw [← axisLift_eq_normalized]
    exact projection_axisLift Γ c δ

private theorem moving_edge_arc_avoids_oriented_frontier
    (b c d : Classes.Primitive Γ) (f : ClosedLoop (OrbitSurface Γ))
    (hf : (primitiveLoop Γ (Classes.representative Γ b)).FreelyHomotopic f)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : π (a 0) ∈ Classes.trace Γ c) (h₁ : π (a ℓ) ∈ Classes.trace Γ d)
    (hbc : Disjoint (Classes.trace Γ c) (Classes.trace Γ b))
    (hbd : Disjoint (Classes.trace Γ d) (Classes.trace Γ b))
    (hDis : Disjoint f.trace (Classes.trace Γ c ∪ Classes.trace Γ d ∪ (π ∘ a) '' Icc 0 ℓ)) :
    ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ b := by
  let B := Classes.representative Γ b
  let γ := (deckEquiv Γ).symm B.deck
  have hDeck : B.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply B.deck).symm
  have hγ := representedAxis_hyperbolic Γ B γ hDeck
  have hAxis := representedAxis_range_eq Γ B γ hγ hDeck
  obtain ⟨F,hF,hEnd⟩ := exists_lift_of_freelyHomotopic Γ _ _ hf
    (primitiveLift Γ B) rfl γ (primitiveLift_endpoints Γ B)
  let G := wholeLift Γ F γ hEnd
  have hProjG := wholeLift_projected_trace Γ f F (congrFun hF) γ hEnd
  intro t ht hCross
  obtain ⟨z,hz,hzEq⟩ := hCross
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hzEq
  let a' : ℝ → ℍ := fun s => δ⁻¹ • a s
  have ha' : Isometry a' := (isometry_smul ℍ ((δ⁻¹ : Γ) : SL(2,ℝ))).comp ha
  have hProj (s : ℝ) : π (a' s) = π (a s) := OrbitSurface.projection_smul Γ δ⁻¹ _
  have h₀' : π (a' 0) ∈ Classes.trace Γ c := (hProj 0).symm ▸ h₀
  have h₁' : π (a' ℓ) ∈ Classes.trace Γ d := (hProj ℓ).symm ▸ h₁
  obtain ⟨P,hP₀,hP⟩ := lifted_waist_frame Γ c (a' 0) h₀'
  obtain ⟨Q,hQ₀,hQ⟩ := lifted_waist_frame Γ d (a' ℓ) h₁'
  have hB : π '' range (hyperbolicAxis γ hγ) = Classes.trace Γ b := by
    rw [← hAxis]
    rfl
  have hP' : Disjoint (range (conjugateAxis P)) (range (hyperbolicAxis γ hγ)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact Set.disjoint_left.mp hbc (hP ▸ mem_image_of_mem π hx) (hB ▸ mem_image_of_mem π hx')
  have hQ' : Disjoint (range (conjugateAxis Q)) (range (hyperbolicAxis γ hγ)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact Set.disjoint_left.mp hbd (hQ ▸ mem_image_of_mem π hx) (hB ▸ mem_image_of_mem π hx')
  have hG' : Disjoint (range G)
      (range (conjugateAxis P) ∪ range (conjugateAxis Q) ∪ a' '' Icc 0 ℓ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r,rfl⟩ hR
    have hL : π (G r) ∈ f.trace := hProjG ▸ mem_range_self (f := π ∘ G) r
    apply Set.disjoint_left.mp hDis hL
    rcases hR with (hR | hR) | hR
    · exact Or.inl (Or.inl (hP ▸ mem_image_of_mem π hR))
    · exact Or.inl (Or.inr (hQ ▸ mem_image_of_mem π hR))
    · obtain ⟨s,hs,hGs⟩ := hR
      exact Or.inr ⟨s,hs,(hProj s).symm.trans (congrArg π hGs)⟩
  have hNew : a' t ∈ range (hyperbolicAxis γ hγ) := by
    rw [← hAxis]
    rw [show a' t = δ⁻¹ • a t from rfl, ← hδ, inv_smul_smul]
    exact hz
  exact (arc_avoids_axis_of_periodic_frontier γ hγ G
    (wholeLift_add_one Γ F γ hEnd) P Q a' ha' ℓ hℓ hP₀ hQ₀ hP' hQ' hG' t ht) hNew

/-- Tightening an actual regular-neighborhood frontier that avoids the
two old geodesics and the original arc preserves avoidance of the whole
open arc, provided the tightened cuff is disjoint from the old waists. -/
theorem moving_edge_arc_avoids_straightened_frontier
    (b c d : Classes.Primitive Γ) (f : ClosedLoop (OrbitSurface Γ))
    (hf : (primitiveLoop Γ (Classes.representative Γ b)).UnorientedFreelyHomotopic f)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : π (a 0) ∈ Classes.trace Γ c) (h₁ : π (a ℓ) ∈ Classes.trace Γ d)
    (hbc : Disjoint (Classes.trace Γ c) (Classes.trace Γ b))
    (hbd : Disjoint (Classes.trace Γ d) (Classes.trace Γ b))
    (hDis : Disjoint f.trace (Classes.trace Γ c ∪ Classes.trace Γ d ∪ (π ∘ a) '' Icc 0 ℓ)) :
    ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ b := by
  rcases hf with hf | hf
  · exact moving_edge_arc_avoids_oriented_frontier Γ b c d f hf a ha ℓ hℓ h₀ h₁ hbc hbd hDis
  · have hTrace : f.reverse.trace = f.trace := by
      change range (f.map ∘ unitInterval.symm) = range f.map
      rw [range_comp, unitInterval.symm_bijective.surjective.range_eq, image_univ]
    rw [← hTrace] at hDis
    exact moving_edge_arc_avoids_oriented_frontier Γ b c d f.reverse hf a ha ℓ hℓ h₀ h₁ hbc hbd hDis

end WP.V5.Stage1.LeafNeighborhood
