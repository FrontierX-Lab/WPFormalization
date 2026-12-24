import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspFrameIncidence
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialUniform

/-! At an actual upstairs point, at most one prescribed left coset
places it above the boundary of a given original cusp. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

/-- The physical height in the original cusp frame for a left coset. -/
def cuspCosetHeight (q : CuspCosets Γ C j) (z : ℍ) : ℝ :=
  ((C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z).im

/-- The framed height can be evaluated in any representative of the original coset. -/
theorem cuspCosetHeight_mk (d : Γ) (z : ℍ) :
    cuspCosetHeight Γ C j (leftPeripheralCoset Γ C j d) z =
      ((C.scaling j)⁻¹ • ((d : SL(2,ℝ)) • z)).im := by
  have h := initial_eisenstein_term_of_left_peripheral_representative Γ C j 1 z d
  change ((cuspCosetHeight Γ C j (leftPeripheralCoset Γ C j d) z : ℝ) : ℂ) ^ (1 : ℂ) = _ at h
  simp only [Complex.cpow_one] at h
  exact Complex.ofReal_inj.mp h

/-- The exact exponential bound for the original framed height on a hyperbolic ball. -/
theorem cuspCosetHeight_le_exp_dist (q : CuspCosets Γ C j) (z w : ℍ) :
    cuspCosetHeight Γ C j q z ≤ cuspCosetHeight Γ C j q w * Real.exp (dist z w) := by
  let A := (C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))
  have h := UpperHalfPlane.im_le_im_mul_exp_dist (A • z) (A • w)
  rw [(isometry_smul ℍ A).dist_eq] at h
  simpa only [cuspCosetHeight,A,mul_smul] using h

private theorem original_deep_cusp_period_reduce (z : ℍ) (hz : C.height j < z.im) :
    ∃ p : Cusps.Cylinder (C.height j),
      (C.generator j)^⌊z.re⌋ • (C.scaling j • Cusps.upperPoint p.val.1
        ⟨p.val.2,(C.height_pos j).trans p.property.2⟩) = C.scaling j • z := by
  let p : Cusps.Cylinder (C.height j) :=
    ⟨(Int.fract z.re,z.im),⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,hz⟩⟩
  refine ⟨p,?_⟩
  change ((C.generator j : SL(2,ℝ))^⌊z.re⌋) • (C.scaling j • Cusps.upperPoint
    (Int.fract z.re) ⟨z.im,z.im_pos⟩) = C.scaling j • z
  have hZ : Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩ = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simp [Cusps.upperPoint,UpperHalfPlane.coe_re]
    · simp [Cusps.upperPoint,UpperHalfPlane.coe_im]
  rw [original_cusp_generator_zpow_moves_period Γ C j,Int.fract_add_floor,hZ]

variable [IsCancelSMul Γ ℍ]

/-- Above the prescribed height, the original embedded cusp chart singles
out one left peripheral coset for every upstairs point. -/
theorem deep_cuspCosetHeight_unique {z : ℍ} {q r : CuspCosets Γ C j}
    (hq : C.height j < cuspCosetHeight Γ C j q z)
    (hr : C.height j < cuspCosetHeight Γ C j r z) : q = r := by
  let zq := (C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z
  let zr := (C.scaling j)⁻¹ • ((r.out : Γ) : SL(2,ℝ)) • z
  obtain ⟨p,hp⟩ := original_deep_cusp_period_reduce Γ C j zq hq
  obtain ⟨t,ht⟩ := original_deep_cusp_period_reduce Γ C j zr hr
  let W (a : Cusps.Cylinder (C.height j)) : ℍ := C.scaling j • Cusps.upperPoint a.val.1
    ⟨a.val.2,(C.height_pos j).trans a.property.2⟩
  have hqAct : (C.generator j)^⌊zq.re⌋ • W p = q.out • z := by
    change (C.generator j)^⌊zq.re⌋ • W p = ((q.out : Γ) : SL(2,ℝ)) • z
    simpa only [W,zq,smul_inv_smul] using hp
  have hrAct : (C.generator j)^⌊zr.re⌋ • W t = r.out • z := by
    change (C.generator j)^⌊zr.re⌋ • W t = ((r.out : Γ) : SL(2,ℝ)) • z
    simpa only [W,zr,smul_inv_smul] using ht
  have hpt : p = t := by
    apply C.injective j
    change OrbitSurface.projection Γ (W p) = OrbitSurface.projection Γ (W t)
    have hP := congrArg (OrbitSurface.projection Γ) hqAct
    have hT := congrArg (OrbitSurface.projection Γ) hrAct
    simp only [OrbitSurface.projection_smul] at hP hT
    exact hP.trans hT.symm
  rw [hpt] at hqAct
  let n : ℤ := ⌊zq.re⌋ - ⌊zr.re⌋
  have hAct : q.out • z = ((C.generator j)^n * r.out) • z := by
    rw [←hqAct,mul_smul,←hrAct,←mul_smul,←zpow_add]
    congr 2
    dsimp [n]
    ring
  have hD : q.out = (C.generator j)^n * r.out := IsCancelSMul.right_cancel _ _ z hAct
  rw [← Quotient.out_eq q,← Quotient.out_eq r]
  exact (leftPeripheralCoset_eq_iff Γ C j _ _).mpr ⟨n,hD⟩

#print axioms cuspCosetHeight_mk
#print axioms cuspCosetHeight_le_exp_dist
#print axioms deep_cuspCosetHeight_unique

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
