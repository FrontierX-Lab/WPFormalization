import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspCosetPeriods

/-! The zero lower-left entry detects the common actual ideal end.
In the original atlas it occurs only in the single diagonal left coset. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- The exact Möbius height on the physical upper half-plane. -/
theorem actual_mobius_height (A : SL(2,ℝ)) (z : ℍ) :
    (A • z).im = z.im / ((A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  change (g • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |A.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom g z) = _
  rw [A.property,abs_one,one_mul]
  have hNorm : Complex.normSq (UpperHalfPlane.denom g z) =
      (A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2 := by
    change Complex.normSq ((A 1 0 : ℂ)*(z : ℂ)+A 1 1) = _
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  rw [hNorm]

private theorem lower_right_ne_zero_of_lower_left_zero (A : SL(2,ℝ)) (h : A 1 0 = 0) :
    A 1 1 ≠ 0 := by
  have hD := A.property
  rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hD
  exact fun he => by rw [he,mul_zero] at hD; norm_num at hD

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- At any height above the original cusp chart boundary, horizontal
period reduction places the same quotient point in the exact atlas tail. -/
theorem actual_cusp_point_mem_atlas_tail_of_height (i : Fin C.count)
    (z : ℍ) (hz : C.height i < z.im) :
    OrbitSurface.projection Γ (C.scaling i • z) ∈
      range (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) := by
  let y : {y : ℝ // 0 < y} := ⟨z.im,z.im_pos⟩
  let p : Cusps.Cylinder (C.height i) :=
    ⟨(Int.fract z.re,z.im),⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,hz⟩⟩
  have hZ : Cusps.upperPoint z.re y = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simp [Cusps.upperPoint,y,UpperHalfPlane.coe_re]
    · simp [Cusps.upperPoint,y,UpperHalfPlane.coe_im]
  have hL := original_cusp_generator_zpow_moves_period Γ C i ⌊z.re⌋ (Int.fract z.re) y
  rw [Int.fract_add_floor,hZ] at hL
  refine ⟨p,?_⟩
  have hP := OrbitSurface.projection_smul Γ ((C.generator i)^⌊z.re⌋)
    (C.scaling i • Cusps.upperPoint (Int.fract z.re) y)
  exact hP.symm.trans (congrArg (OrbitSurface.projection Γ) hL)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A matrix with zero lower-left entry sends the same ideal direction
between the two actual cusp frames. Disjoint atlas tails make it the
same cusp, and the given primitive period generates the stabilizer. -/
theorem cusp_frame_lower_left_zero_iff
    (i j : Fin C.count) (d : Γ) :
    cuspFrameBetween Γ C i j d 1 0 = 0 ↔
      i = j ∧ d ∈ Subgroup.zpowers (C.generator j) := by
  constructor
  · intro h
    let A := cuspFrameBetween Γ C i j d
    have hA : A 1 0 = 0 := h
    have hRight := lower_right_ne_zero_of_lower_left_zero A hA
    let Y := max (C.height i) (C.height j*(A 1 1)^2)+1
    have hYi : C.height i < Y := (le_max_left _ _).trans_lt (lt_add_one _)
    have hYj : C.height j*(A 1 1)^2 < Y := (le_max_right _ _).trans_lt (lt_add_one _)
    let y : {y : ℝ // 0 < y} := ⟨Y,(C.height_pos i).trans hYi⟩
    let z := Cusps.upperPoint 0 y
    have hIz : z.im = Y := by simp [z,Cusps.upperPoint,y]
    have hHeight : C.height j < (A • z).im := by
      rw [actual_mobius_height,hA,zero_mul,zero_add,zero_mul,zero_pow (by decide : (2 : ℕ) ≠ 0),
        add_zero,hIz]
      exact (lt_div_iff₀ (sq_pos_of_ne_zero hRight)).mpr hYj
    have hTaili := actual_cusp_point_mem_atlas_tail_of_height Γ C i z (hIz.symm ▸ hYi)
    have hTailj := actual_cusp_point_mem_atlas_tail_of_height Γ C j (A • z) hHeight
    have hP : OrbitSurface.projection Γ (C.scaling j • (A • z)) =
        OrbitSurface.projection Γ (C.scaling i • z) := by
      have hAx : C.scaling j • (A • z) =
          (d : SL(2,ℝ)) • (C.scaling i • z) := by
        simp only [A,cuspFrameBetween,mul_smul,smul_inv_smul]
      rw [hAx]
      exact OrbitSurface.projection_smul Γ d _
    have hIJ : i = j := by
      by_contra hNe
      exact Set.disjoint_left.mp (C.disjoint i j hNe) hTaili (hP ▸ hTailj)
    subst i
    obtain ⟨m,hm⟩ := (C.stabilizer j d).mp h
    exact ⟨rfl,m,hm.symm⟩
  · rintro ⟨rfl,m,hm⟩
    exact (C.stabilizer i d).mpr ⟨m,hm.symm⟩

/-- The nonzero matrix directions are exactly the ordinary cosets after
removing the diagonal identity coset. -/
theorem cusp_coset_lower_left_nonzero_iff
    (i j : Fin C.count) (q : CuspCosets Γ C j) :
    cuspFrameBetween Γ C i j q.out 1 0 ≠ 0 ↔
      ¬ (i = j ∧ q = leftPeripheralCoset Γ C j 1) := by
  have hQ : leftPeripheralCoset Γ C j q.out = q := Quotient.out_eq q
  rw [ne_eq,cusp_frame_lower_left_zero_iff Γ C i j]
  apply not_congr
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨m,hm⟩
    exact hQ.symm.trans ((leftPeripheralCoset_eq_iff Γ C j _ _).mpr
      ⟨m,by simpa only [mul_one] using hm.symm⟩)
  · intro he
    obtain ⟨m,hm⟩ := (leftPeripheralCoset_eq_iff Γ C j _ _).mp (hQ.trans he)
    exact ⟨m,by simpa only [mul_one] using hm.symm⟩

#print axioms cusp_frame_lower_left_zero_iff
#print axioms cusp_coset_lower_left_nonzero_iff

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
