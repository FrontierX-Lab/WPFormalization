import Papers.WP.Proof.Topology.PlanarRelativeJordanChange
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Ambient change of planar Jordan curves with the original finite marks fixed. -/

noncomputable section

set_option autoImplicit false
open Set Function Metric
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive
open WP.Topology.PlanarRelativeJordanChange WP.Topology.PlanarMarkedPointMotion
open scoped Pointwise unitInterval

namespace WP.Topology.PlanarMarkedJordanChange

private def roundLoop (r : ℝ) : ClosedLoop ℂ where
  map := ⟨fun t => r • (circleParam t.val).val,
    ((continuous_subtype_val.comp continuous_circleParam).comp continuous_subtype_val).const_smul r⟩
  closed := by
    change r • (circleParam 0).val = r • (circleParam 1).val
    rw [circleParam_closes]

private theorem roundLoop_circleMap (r : ℝ) (z : LoopCircle) :
    (roundLoop r).circleMap z = r • (circleDomain z).val := by
  induction z using Quot.ind with
  | _ t =>
    rw [circleDomain_mk]
    rfl

private theorem roundLoop_trace (r : ℝ) (hr : 0 < r) :
    (roundLoop r).trace = sphere (0 : ℂ) r := by
  have h : (roundLoop r).trace = r • sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨(circleParam t.val).val,(circleParam t.val).property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,he⟩ := circleParam_surjOn (Set.mem_univ (⟨x,hx⟩ : sphere (0 : ℂ) 1))
      exact ⟨⟨t,ht⟩,congrArg (fun a : sphere (0 : ℂ) 1 => r • a.val) he⟩
  rw [h, _root_.smul_sphere _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hr.le, mul_one]

private def roundDiskMap (r : ℝ) : C(ClosedDisk,ℂ) :=
  ⟨fun x => r • x.val, continuous_subtype_val.const_smul r⟩

private theorem range_roundDiskMap (r : ℝ) (hr : 0 < r) :
    range (roundDiskMap r) = closedBall (0 : ℂ) r := by
  have hh : range (roundDiskMap r) = r • closedBall (0 : ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  exact hh.trans (smul_unitClosedBall_of_nonneg hr.le)

private def roundDisk (r : ℝ) (hr : 0 < r) : DiskBoundedBy (roundLoop r) where
  map := roundDiskMap r
  embedding := by
    let _ : CompactSpace ClosedDisk :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    exact ((roundDiskMap r).continuous.isClosedEmbedding
      ((LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne').injective.comp
        Subtype.val_injective)).toIsEmbedding
  circle := circleDomain
  boundary := fun z => (roundLoop_circleMap r z).symm
  inner_open := by
    have h : (roundDiskMap r) '' {z : ClosedDisk | dist z.val 0 < 1} =
        r • ball (0 : ℂ) 1 := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.val,hz,rfl⟩
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z,le_of_lt (mem_ball.mp hz)⟩,hz,rfl⟩
    rw [h,smul_unitBall_of_pos hr]
    exact isOpen_ball
  frontier_eq := by rw [range_roundDiskMap r hr,frontier_closedBall _ hr.ne',roundLoop_trace r hr]

private theorem isCompact_disk_range {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    IsCompact (range D.map) := by
  let _ : CompactSpace ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact isCompact_range D.map.continuous

private theorem image_mem_iff (H : ℂ ≃ₜ ℂ) {S T : Set ℂ} (h : H '' S = T) (x : ℂ) :
    H x ∈ T ↔ x ∈ S := by
  rw [← h, H.injective.mem_set_image]

private theorem exists_unit_normalization {g : ClosedLoop ℂ} (E : DiskBoundedBy g) :
    ∃ (J : ℂ ≃ₜ ℂ),
      (∀ x : ℂ, ‖J x‖ < 1 ↔ x ∈ interior (range E.map)) ∧
      (∀ x : ℂ, ‖J x‖ = 1 ↔ x ∈ g.trace) ∧
      (∀ z : LoopCircle, J (g.circleMap z) = (circleDomain z).val) := by
  obtain ⟨J,hJ,hCircle⟩ :=
    exists_jordan_homeomorph E (roundDisk 1 zero_lt_one) (Homeomorph.refl _)
  have hClosed := hJ.trans (range_roundDiskMap 1 zero_lt_one)
  have hOpen : J '' interior (range E.map) = ball 0 1 := by
    rw [J.image_interior,hClosed,interior_closedBall _ one_ne_zero]
  have hBorder : J '' g.trace = sphere 0 1 := by
    rw [← E.frontier_eq,J.image_frontier,hClosed,frontier_closedBall _ one_ne_zero]
  refine ⟨J,fun x => ?_,fun x => ?_,fun z => ?_⟩
  · simpa only [mem_ball,dist_zero_right] using image_mem_iff J hOpen x
  · simpa only [mem_sphere,dist_zero_right] using image_mem_iff J hBorder x
  · simpa only [Homeomorph.refl_apply,roundLoop_circleMap,one_smul,id_eq] using hCircle z

/-- Matching marked partitions admit a compactly supported ambient
homeomorphism matching the circles and the specified corresponding marks. -/
theorem exists_relative_jordan_change_matching_marks
    {ι : Type*} [Finite ι] {f g : ClosedLoop ℂ} (D : DiskBoundedBy f) (E : DiskBoundedBy g)
    (p q : ι → ℂ) (hp : Injective p) (hq : Injective q)
    (hf : ∀ i, p i ∉ f.trace) (hg : ∀ i, q i ∉ g.trace)
    (hSide : ∀ i, p i ∈ interior (range D.map) ↔ q i ∈ interior (range E.map)) :
    ∃ (H : ℂ ≃ₜ ℂ) (ρ : LoopCircle ≃ₜ LoopCircle) (K : Set ℂ),
      IsCompact K ∧ EqOn H id Kᶜ ∧ (∀ i, H (p i) = q i) ∧
      ∀ z : LoopCircle, H (f.circleMap z) = g.circleMap (ρ z) := by
  classical
  let _ := Fintype.ofFinite ι
  have hBound := ((isCompact_disk_range D).union (isCompact_disk_range E)).isBounded
  obtain ⟨b,hb⟩ := hBound.subset_closedBall (0 : ℂ)
  let r := max b 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right b (0 : ℝ)]
  have hbr : b < r := by dsimp [r]; linarith [le_max_left b (0 : ℝ)]
  let O := roundDisk r hr
  have hO : interior (range O.map) = ball 0 r := by
    change interior (range (roundDiskMap r)) = _
    rw [range_roundDiskMap r hr,interior_closedBall _ hr.ne']
  have hD : range D.map ⊆ interior (range O.map) := by
    rw [hO]
    exact (subset_union_left.trans hb).trans (closedBall_subset_ball hbr)
  have hE : range E.map ⊆ interior (range O.map) := by
    rw [hO]
    exact (subset_union_right.trans hb).trans (closedBall_subset_ball hbr)
  obtain ⟨H₀,ρ,hAway,hRange,hCurve⟩ := exists_relative_jordan_change D E O hD hE
  have hInterior : H₀ '' interior (range D.map) = interior (range E.map) := by
    rw [H₀.image_interior,hRange]
  have hFrontier : H₀ '' f.trace = g.trace := by
    rw [←D.frontier_eq,←E.frontier_eq,H₀.image_frontier,hRange]
  obtain ⟨J,hNorm,hBorder,hJCircle⟩ := exists_unit_normalization E
  let a (i : ι) := J (H₀ (p i))
  let c (i : ι) := J (q i)
  have hNoA (i : ι) : ‖a i‖ ≠ 1 :=
    fun h => hf i ((image_mem_iff H₀ hFrontier (p i)).mp ((hBorder _).mp h))
  have hNoC (i : ι) : ‖c i‖ ≠ 1 := fun h => hg i ((hBorder _).mp h)
  have hSame (i : ι) : ‖a i‖ < 1 ↔ ‖c i‖ < 1 :=
    (hNorm _).trans ((image_mem_iff H₀ hInterior (p i)).trans ((hSide i).trans (hNorm _).symm))
  obtain ⟨B,L,hL,hLS,hBA,hB⟩ := exists_circle_fixed_homeomorph_matching_marks a c
    (J.injective.comp (H₀.injective.comp hp)) (J.injective.comp hq) hNoA hNoC hSame
  let K := range O.map ∪ J.symm '' L
  let H := H₀.trans (J.trans (B.trans J.symm))
  refine ⟨H,ρ,K,(isCompact_disk_range O).union (hL.image J.symm.continuous),?_,?_,?_⟩
  · intro x hx
    have hxO : x ∉ range O.map := fun h => hx (Or.inl h)
    have hxL : J x ∉ L := fun h => hx (Or.inr ⟨J x,h,J.symm_apply_apply x⟩)
    change J.symm (B (J (H₀ x))) = x
    rw [hAway (show x ∈ (interior (range O.map))ᶜ from fun h => hxO (interior_subset h)),
      id_eq,hBA (show J x ∈ Lᶜ from hxL),id_eq,J.symm_apply_apply]
  · intro i
    change J.symm (B (a i)) = q i
    rw [hB i]
    exact J.symm_apply_apply _
  · intro z
    change J.symm (B (J (H₀ (f.circleMap z)))) = _
    rw [hCurve z]
    have hz : J (g.circleMap (ρ z)) ∈ sphere (0 : ℂ) 1 :=
      hJCircle (ρ z) ▸ (circleDomain (ρ z)).property
    have hnot : J (g.circleMap (ρ z)) ∈ Lᶜ := fun h => hLS h hz
    rw [hBA hnot,id_eq,J.symm_apply_apply]

/-- Curves with the same finite marked partition admit a compactly supported
ambient homeomorphism matching their circle maps and fixing each mark. -/
theorem exists_marked_relative_jordan_change
    {ι : Type*} [Finite ι] {f g : ClosedLoop ℂ} (D : DiskBoundedBy f) (E : DiskBoundedBy g)
    (p : ι → ℂ) (hp : Injective p)
    (hf : ∀ i, p i ∉ f.trace) (hg : ∀ i, p i ∉ g.trace)
    (hSide : ∀ i, p i ∈ interior (range D.map) ↔ p i ∈ interior (range E.map)) :
    ∃ (H : ℂ ≃ₜ ℂ) (ρ : LoopCircle ≃ₜ LoopCircle) (K : Set ℂ),
      IsCompact K ∧ EqOn H id Kᶜ ∧ (∀ i, H (p i) = p i) ∧
      ∀ z : LoopCircle, H (f.circleMap z) = g.circleMap (ρ z) :=
  exists_relative_jordan_change_matching_marks D E p p hp hp hf hg hSide

#print axioms exists_relative_jordan_change_matching_marks
#print axioms exists_marked_relative_jordan_change

end WP.Topology.PlanarMarkedJordanChange
