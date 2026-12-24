import Papers.WP.Proof.Topology.Clutching.JordanFreeWinding
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourPuncturesDoubleCrossing
import Papers.WP.Proof.Topology.Clutching.FreePuncturedWinding

/-! Winding detects that the realized alternate loop cannot be moved
away from the actual normalized old seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Metric Function _root_.Topology
open scoped unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.ComplexPhaseHomotopy WP.Topology.FreePuncturedWinding
open WP.Topology.SimpleLoopPrimitive (mapLoop)
open WP.Topology.PlanarJordanBridge (circleParam)

private def shiftMark (a : ℂ) (ha : a ∉ fourPuncturePlane) :
    C(fourPuncturePlane,PuncturedComplex) :=
  ⟨fun z => ⟨z.val-a,sub_ne_zero.mpr fun he => ha (he ▸ z.property)⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

private theorem minusOne_missing : (-1 : ℂ) ∉ fourPuncturePlane := fun h => h.1 rfl
private theorem zero_missing : (0 : ℂ) ∉ fourPuncturePlane := fun h => h.2.1 rfl
private theorem one_missing : (1 : ℂ) ∉ fourPuncturePlane := fun h => h.2.2 rfl

private theorem norm_real_half : ‖(1/2 : ℂ)‖ = 1/2 := by
  rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,Complex.norm_real]
  norm_num

private theorem norm_three_halves : ‖(3/2 : ℂ)‖ = 3/2 := by
  rw [show (3/2 : ℂ) = ((3/2 : ℝ) : ℂ) by norm_num,Complex.norm_real]
  norm_num

private theorem norm_four_thirds : ‖(4/3 : ℂ)‖ = 4/3 := by
  rw [show (4/3 : ℂ) = ((4/3 : ℝ) : ℂ) by norm_num,Complex.norm_real]
  norm_num

private theorem leftCircle_iff_norm (z : ℂ) :
    z ∈ leftFourPunctureCircle ↔ ‖z+(1/2 : ℂ)‖ = 3/4 := by
  have he : ‖z+(1/2:ℂ)‖^2 = (z.re+1/2)^2+z.im^2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply,pow_two]
  change (z.re+1/2)^2+z.im^2=9/16 ↔ _
  rw [← he]
  constructor
  · intro hx
    nlinarith only [hx,norm_nonneg (z+(1/2:ℂ))]
  · intro hx
    rw [hx]
    norm_num

theorem four_puncture_left_seam_compact :
    IsCompact (Subtype.val ⁻¹' leftFourPunctureCircle : Set fourPuncturePlane) := by
  have hC : leftFourPunctureCircle = sphere (-(1/2 : ℂ)) (3/4) := by
    ext z
    rw [leftCircle_iff_norm,mem_sphere,dist_eq_norm,sub_neg_eq_add]
  have hSub : leftFourPunctureCircle ⊆ fourPuncturePlane := by
    intro z hz
    refine ⟨fun he => ?_,fun he => ?_,fun he => ?_⟩ <;> subst z <;>
      norm_num [leftFourPunctureCircle] at hz
  let F (z : leftFourPunctureCircle) : fourPuncturePlane := ⟨z.val,hSub z.property⟩
  have hF : Continuous F := continuous_subtype_val.subtype_mk _
  have hRange : range F = (Subtype.val ⁻¹' leftFourPunctureCircle : Set fourPuncturePlane) := by
    ext z
    constructor
    · rintro ⟨w,hw⟩
      change z.val ∈ leftFourPunctureCircle
      rw [← congrArg Subtype.val hw]
      exact w.property
    · intro hz
      exact ⟨⟨z.val,hz⟩,rfl⟩
  rw [← hRange]
  have : CompactSpace leftFourPunctureCircle := isCompact_iff_compactSpace.mp (hC.symm ▸ isCompact_sphere _ _)
  exact isCompact_range hF

theorem four_puncture_left_seam_proper :
    ∃ p : fourPuncturePlane, p.val ∉ leftFourPunctureCircle := by
  refine ⟨⟨(2 : ℂ),?_⟩,?_⟩
  · norm_num [fourPuncturePlane]
  · norm_num [leftFourPunctureCircle]

private theorem right_loop_winding_one (f : ClosedLoop fourPuncturePlane)
    (hf : ∀ t, (f.map t).val = (1/2 : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val)
    (a : ℂ) (ha : a ∉ fourPuncturePlane) (hA : ‖a-(1/2:ℂ)‖ < 3/4) :
    closedWinding (mapLoop (shiftMark a ha) f) = 1 := by
  apply closedWinding_eq_one_of_circle_fraction _
    ((4/3 : ℂ)*(a-(1/2:ℂ))) 0 (4/3)
  · rw [norm_mul,norm_four_thirds]
    nlinarith only [hA]
  · rw [norm_zero,norm_four_thirds]
    norm_num
  · intro t
    change (f.map t).val - a = _
    rw [hf]
    simp only [zero_mul,zero_add,Algebra.smul_def]
    push_cast
    field_simp
    ring

private theorem right_loop_winding_minusOne_zero (f : ClosedLoop fourPuncturePlane)
    (hf : ∀ t, (f.map t).val = (1/2 : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val) :
    closedWinding (mapLoop (shiftMark (-1) minusOne_missing) f) = 0 := by
  apply closedWinding_eq_zero_of_convex _ (closedBall (3/2 : ℂ) (3/4)) (convex_closedBall _ _) ?_ ?_
  · rw [mem_closedBall,dist_eq_norm,zero_sub,norm_neg,norm_three_halves]
    norm_num
  · intro t
    change (f.map t).val - (-1 : ℂ) ∈ _
    rw [hf,mem_closedBall,dist_eq_norm]
    have h : (1/2 : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val - (-1 : ℂ) - (3/2 : ℂ) =
        (3/4 : ℝ) • (circleParam (t : ℝ)).val := by ring
    rw [h,norm_smul,mem_sphere_zero_iff_norm.mp (circleParam (t : ℝ)).property]
    norm_num

private theorem winding_one_zero_of_inside_left (f : ClosedLoop fourPuncturePlane)
    (hf : ∀ t, ‖(f.map t).val+(1/2 : ℂ)‖ < 3/4) :
    closedWinding (mapLoop (shiftMark 1 one_missing) f) = 0 := by
  apply closedWinding_eq_zero_of_convex _ (ball (-(3/2) : ℂ) (3/4)) (convex_ball _ _) ?_ ?_
  · rw [mem_ball,dist_eq_norm,zero_sub,neg_neg,norm_three_halves]
    norm_num
  · intro t
    change (f.map t).val - (1 : ℂ) ∈ _
    rw [mem_ball,dist_eq_norm,show (f.map t).val - (1:ℂ) - -(3/2 : ℂ) = (f.map t).val + (1/2 : ℂ) by ring]
    exact hf t

/-- A loop on the original left seam cannot have the winding of the
right replacement around the outside mark. -/
theorem four_puncture_one_winding_excludes_left_seam
    {f g : ClosedLoop fourPuncturePlane} (h : f.FreelyHomotopic g)
    (hOne : closedWinding (mapLoop (shiftMark 1 one_missing) f) = 1)
    (hOld : g.trace ⊆ Subtype.val ⁻¹' leftFourPunctureCircle) : False := by
  have hZero : closedWinding (mapLoop (shiftMark 1 one_missing) g) = 0 := by
    apply closedWinding_eq_zero_of_convex _ (closedBall (-(3/2) : ℂ) (3/4))
      (convex_closedBall _ _) ?_ ?_
    · rw [mem_closedBall,dist_eq_norm,zero_sub,neg_neg,norm_three_halves]
      norm_num
    · intro t
      change (g.map t).val - (1 : ℂ) ∈ _
      rw [mem_closedBall,dist_eq_norm,show (g.map t).val - (1:ℂ) - -(3/2 : ℂ) =
        (g.map t).val + (1/2 : ℂ) by ring]
      exact ((leftCircle_iff_norm _).mp (hOld (mem_range_self t))).le
  have he := closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMark 1 one_missing) h)
  exact (by decide : (1 : ℤ) ≠ 0) (hOne.symm.trans (he.trans hZero))

#print axioms four_puncture_one_winding_excludes_left_seam

private theorem winding_zero_eq_minusOne_of_outside_left (f : ClosedLoop fourPuncturePlane)
    (hf : ∀ t, 3/4 < ‖(f.map t).val+(1/2 : ℂ)‖) :
    closedWinding (mapLoop (shiftMark 0 zero_missing) f) =
      closedWinding (mapLoop (shiftMark (-1) minusOne_missing) f) := by
  let u (s : I) : ℂ := -(s.val : ℂ)
  let z (p : I × I) := (f.map p.2).val - u p.1
  have hU (s : I) : ‖u s+(1/2 : ℂ)‖ ≤ 1/2 := by
    have hEq : u s+(1/2:ℂ) = ((-(s:ℝ)+1/2 : ℝ) : ℂ) := by simp [u]
    rw [hEq,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [s.property.1,s.property.2]
  have hZ (p : I × I) : z p ≠ 0 := by
    intro h
    have he : (f.map p.2).val = u p.1 := sub_eq_zero.mp h
    have hlt := hf p.2
    rw [he] at hlt
    linarith only [hlt,hU p.1]
  apply closedWinding_eq_of_freelyHomotopic
  refine ⟨{
    toFun := fun p => ⟨z p,hZ p⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · have hu : Continuous u := (Complex.continuous_ofReal.comp continuous_subtype_val).neg
    exact (((continuous_subtype_val.comp f.map.continuous).comp continuous_snd).sub
      (hu.comp continuous_fst)).subtype_mk _
  · intro t
    apply Subtype.ext
    change (f.map t).val - u 0 = (f.map t).val - 0
    simp [u]
  · intro t
    apply Subtype.ext
    change (f.map t).val - u 1 = (f.map t).val - (-1)
    simp [u]
  · intro t
    apply Subtype.ext
    change (f.map 0).val - u t = (f.map 1).val - u t
    rw [f.closed]

/-- Every freely homotopic loop in the actual punctured plane meets the
old seam. The right replacement has nonzero winding about the two
marked ends it selects and zero winding about the remaining finite end. -/
theorem four_puncture_right_loop_forces_seam_crossing :
    ∃ f : ClosedLoop fourPuncturePlane, f.Simple ∧
      f.trace = Subtype.val ⁻¹' rightFourPunctureCircle ∧
      closedWinding (mapLoop (shiftMark 0 zero_missing) f) = 1 ∧
      closedWinding (mapLoop (shiftMark 1 one_missing) f) = 1 ∧
      closedWinding (mapLoop (shiftMark (-1) minusOne_missing) f) = 0 ∧
      ∀ g : ClosedLoop fourPuncturePlane, f.FreelyHomotopic g →
        (g.trace ∩ (Subtype.val ⁻¹' leftFourPunctureCircle)).Nonempty := by
  obtain ⟨f,hSimple,hTrace,hParam⟩ := four_puncture_right_loop_parameter
  have h₀ := right_loop_winding_one f hParam 0 zero_missing (by
    rw [zero_sub,norm_neg,norm_real_half]
    norm_num)
  have h₁ := right_loop_winding_one f hParam 1 one_missing (by
    rw [show (1 : ℂ) - (1/2 : ℂ) = (1/2 : ℂ) by ring,norm_real_half]
    norm_num)
  have hN := right_loop_winding_minusOne_zero f hParam
  refine ⟨f,hSimple,hTrace,h₀,h₁,hN,fun g hg => ?_⟩
  by_contra hNo
  let F (t : I) := ‖(g.map t).val+(1/2:ℂ)‖
  have hF : Continuous F := ((continuous_subtype_val.comp g.map.continuous).add continuous_const).norm
  have hNe (t : I) : F t ≠ 3/4 := by
    intro ht
    exact hNo ⟨g.map t,mem_range_self t,(leftCircle_iff_norm _).mpr ht⟩
  have hConn := isPreconnected_iff_ordConnected.mp (isConnected_range hF).isPreconnected
  have hSep : (∀ t, F t < 3/4) ∨ (∀ t, 3/4 < F t) := by
    rcases lt_or_gt_of_ne (hNe 0) with h | h
    · left
      intro t
      by_contra! ht
      obtain ⟨r,hr⟩ := hConn.out (mem_range_self (0:I)) (mem_range_self t) ⟨h.le,ht⟩
      exact hNe r hr
    · right
      intro t
      by_contra! ht
      obtain ⟨r,hr⟩ := hConn.out (mem_range_self t) (mem_range_self (0:I)) ⟨ht,h.le⟩
      exact hNe r hr
  have hInv (a : ℂ) (ha : a ∉ fourPuncturePlane) :=
    closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMark a ha) hg)
  rcases hSep with h | h
  · have he := winding_one_zero_of_inside_left g h
    exact (by decide : (1 : ℤ) ≠ 0) (h₁.symm.trans ((hInv 1 one_missing).trans he))
  · have he := winding_zero_eq_minusOne_of_outside_left g h
    exact (by decide : (1 : ℤ) ≠ 0) (h₀.symm.trans ((hInv 0 zero_missing).trans
      (he.trans ((hInv (-1) minusOne_missing).symm.trans hN))))

#print axioms four_puncture_left_seam_compact
#print axioms four_puncture_left_seam_proper
#print axioms four_puncture_right_loop_forces_seam_crossing

open WP.Topology.SimpleLoopPrimitive (exists_jordan_extension extension_on_loop)
open WP.Topology.PlanarJordanBridge (circleParam_surjOn)

/-- The straightened loop homotopic to the right model circle has the
right model's original marked partition in its own Jordan chart. -/
theorem four_puncture_replacement_jordan_marked_sides_of_winding
    (f g : ClosedLoop fourPuncturePlane) (hg : g.Simple) (hfg : f.FreelyHomotopic g)
    (hf₀ : closedWinding (mapLoop (shiftMark 0 zero_missing) f) = 1)
    (hf₁ : closedWinding (mapLoop (shiftMark 1 one_missing) f) = 1)
    (hfN : closedWinding (mapLoop (shiftMark (-1) minusOne_missing) f) = 0) :
    ∃ E : ℂ ≃ₜ ℂ,
      (∀ t : unitInterval, E (circleParam (t : ℝ)).val = (g.map t).val) ∧
      ‖E.symm 0‖ < 1 ∧ ‖E.symm 1‖ < 1 ∧ 1 < ‖E.symm (-1)‖ := by
  let g₀ := mapLoop (shiftMark 0 zero_missing) g
  have hg₀ : g₀.Simple := by
    intro s hs t ht h
    apply hg hs ht
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change (g.map s).val - 0 = (g.map t).val - 0 at he
    simpa only [sub_zero] using he
  obtain ⟨E,hE⟩ := exists_jordan_extension g₀ hg₀
  have hEg (t : unitInterval) : E (circleParam (t : ℝ)).val = (g.map t).val := by
    have he := extension_on_loop g₀ E hE t
    change E (circleParam (t : ℝ)).val = (g.map t).val - 0 at he
    simpa only [sub_zero] using he
  have hMissing (a : ℂ) (ha : a ∉ fourPuncturePlane) : ‖E.symm a‖ ≠ 1 := by
    intro h
    let z : sphere (0 : ℂ) 1 := ⟨E.symm a,mem_sphere_zero_iff_norm.mpr h⟩
    obtain ⟨t,ht,hz⟩ := circleParam_surjOn (mem_univ z)
    have hP := hEg ⟨t,ht⟩
    change E (circleParam t).val = _ at hP
    rw [hz] at hP
    have hEa : E z.val = a := E.apply_symm_apply _
    exact ha ((hEa.symm.trans hP).symm ▸ (g.map ⟨t,ht⟩).property)
  have hWinding (a : ℂ) (ha : a ∉ fourPuncturePlane) :
      closedWinding (mapLoop (shiftMark a ha) f) = 0 ↔ 1 < ‖E.symm a‖ := by
    let B := E.trans (Homeomorph.subRight a)
    have hB : B.symm 0 = E.symm a := by
      change E.symm (0+a) = E.symm a
      rw [zero_add]
    have hParam (t : unitInterval) :
        B (circleParam (t : ℝ)).val = ((mapLoop (shiftMark a ha) g).map t).val := by
      change E (circleParam (t : ℝ)).val - a = (g.map t).val - a
      rw [hEg]
    have hHom := closedWinding_eq_of_freelyHomotopic (mapLoop_freelyHomotopic (shiftMark a ha) hfg)
    rw [hHom,← hB]
    exact closedWinding_zero_iff_jordan_outside _ B hParam (hB.symm ▸ hMissing a ha)
  have hInside (a : ℂ) (ha : a ∉ fourPuncturePlane)
      (hOne : closedWinding (mapLoop (shiftMark a ha) f) = 1) : ‖E.symm a‖ < 1 := by
    have hNot : ¬1 < ‖E.symm a‖ := fun h => by
      have hZero := (hWinding a ha).mpr h
      rw [hOne] at hZero
      exact Int.one_ne_zero hZero
    exact lt_of_le_of_ne (le_of_not_gt hNot) (hMissing a ha)
  exact ⟨E,hEg,hInside 0 zero_missing hf₀,hInside 1 one_missing hf₁,
    (hWinding (-1) minusOne_missing).mp hfN⟩

theorem four_puncture_replacement_jordan_marked_sides
    (f g : ClosedLoop fourPuncturePlane) (hg : g.Simple) (hfg : f.FreelyHomotopic g)
    (hf : ∀ t, (f.map t).val = (1/2 : ℂ) + (3/4 : ℝ) • (circleParam (t : ℝ)).val) :
    ∃ E : ℂ ≃ₜ ℂ,
      (∀ t : unitInterval, E (circleParam (t : ℝ)).val = (g.map t).val) ∧
      ‖E.symm 0‖ < 1 ∧ ‖E.symm 1‖ < 1 ∧ 1 < ‖E.symm (-1)‖ := by
  apply four_puncture_replacement_jordan_marked_sides_of_winding f g hg hfg
  · apply right_loop_winding_one f hf 0 zero_missing
    rw [zero_sub,norm_neg,norm_real_half]
    norm_num
  · apply right_loop_winding_one f hf 1 one_missing
    rw [show (1 : ℂ)-1/2 = 1/2 by ring,norm_real_half]
    norm_num
  · exact right_loop_winding_minusOne_zero f hf

#print axioms four_puncture_replacement_jordan_marked_sides_of_winding

#print axioms four_puncture_replacement_jordan_marked_sides

end WP.V5.BoundaryRelabelProposal
