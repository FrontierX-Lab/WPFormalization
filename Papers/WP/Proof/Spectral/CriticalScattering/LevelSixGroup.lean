import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Papers.WP.Proof.Local.Representation.Chabauty
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.ParabolicThinCoverage
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility
import Mathlib.Tactic

/-! The actual level-six congruence surface has no elliptic stabilizers. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.CriticalScattering

private theorem trace_mod_two (a d : ZMod 2) : a * d = 1 → a + d = 0 := by
  fin_cases a <;> fin_cases d <;> decide

private theorem trace_mod_three (a d : ZMod 3) : a * d = 1 → a + d ≠ 0 := by
  fin_cases a <;> fin_cases d <;> decide

private theorem diagonal_reduction {N : ℕ} (A : SL(2, ℤ))
    (hc : (A 1 0 : ZMod N) = 0) :
    (A 0 0 : ZMod N) * (A 1 1 : ZMod N) = 1 := by
  have h := congrArg (Int.castRingHom (ZMod N)) A.property
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_one] at h
  change (A 0 0 : ZMod N) * (A 1 1 : ZMod N) - (A 0 1 : ZMod N) * (A 1 0 : ZMod N) = 1 at h
  rwa [hc, mul_zero, sub_zero] at h

/-- The literal integer trace of every matrix in `Γ₀(6)` has absolute value
at least two. Modulo two it is even, and modulo three it is nonzero. -/
theorem levelSix_trace_ge_two (A : SL(2, ℤ)) (hA : A ∈ CongruenceSubgroup.Gamma0 6) :
    2 ≤ |Matrix.trace A.val| := by
  have hc : (6 : ℤ) ∣ A 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (CongruenceSubgroup.Gamma0_mem.mp hA)
  have hc₂ : (A 1 0 : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (dvd_trans (by norm_num) hc)
  have hc₃ : (A 1 0 : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (dvd_trans (by norm_num) hc)
  let t := Matrix.trace A.val
  have ht₂ : (t : ZMod 2) = 0 := by
    rw [show t = A 0 0 + A 1 1 from Matrix.trace_fin_two A.val, Int.cast_add]
    exact trace_mod_two _ _ (diagonal_reduction A hc₂)
  have ht₃ : (t : ZMod 3) ≠ 0 := by
    rw [show t = A 0 0 + A 1 1 from Matrix.trace_fin_two A.val, Int.cast_add]
    exact trace_mod_three _ _ (diagonal_reduction A hc₃)
  change 2 ≤ |t|
  by_contra! h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have hCases : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases hCases with hneg | hzero | hpos
  · norm_num [hneg] at ht₂
  · exact ht₃ (by rw [hzero, Int.cast_zero])
  · norm_num [hpos] at ht₂

private def intToReal : SL(2, ℤ) →* SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

private def realToProjective : SL(2, ℝ) →* PSL(2, ℝ) := QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

/-- The literal congruence group in the same effective real projective
linear action as the original surface quotient. -/
def levelSixProjective : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma0 6).map (realToProjective.comp intToReal)

private theorem intToReal_trace_ge_two (A : SL(2, ℤ)) (hA : A ∈ CongruenceSubgroup.Gamma0 6) :
    2 ≤ |Matrix.trace (intToReal A).val| := by
  have hTrace : Matrix.trace (intToReal A).val = (↑(Matrix.trace A.val : ℤ) : ℝ) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Int.cast_add]
    rfl
  rw [hTrace]
  exact_mod_cast levelSix_trace_ge_two A hA

private theorem real_projective_eq_one_of_fixed_point (A : SL(2, ℝ))
    (hA : 2 ≤ |Matrix.trace A.val|) (z : ℍ) (hz : A • z = z) :
    realToProjective A = 1 := by
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hv : M.val = A.val := by simp [M]
  have hCenter : M ∈ Subgroup.center (GL (Fin 2) ℝ) := by
    by_contra h
    have hp : 0 < M.val.det := by rw [hv, A.property]; norm_num
    have hEll := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hp h ⟨z,hz⟩
    change M.val.discr < 0 at hEll
    rw [Matrix.discr_fin_two, hv, A.property] at hEll
    have hsq : (2 : ℝ)^2 ≤ (Matrix.trace A.val)^2 := by
      rw [← sq_abs (Matrix.trace A.val)]
      exact pow_le_pow_left₀ (by norm_num) hA 2
    nlinarith only [hsq,hEll]
  apply (QuotientGroup.eq_one_iff A).mpr
  apply Subgroup.mem_center_iff.mpr
  intro B
  apply Matrix.SpecialLinearGroup.mapGL_injective (R := ℝ) (S := ℝ)
  simpa only [map_mul, M] using (Subgroup.mem_center_iff.mp hCenter)
    (Matrix.SpecialLinearGroup.mapGL ℝ B)

/-- No nonidentity projective deck transformation of the actual
level-six congruence group fixes an upper-half-plane point. -/
theorem levelSix_projective_free : IsCancelSMul levelSixProjective ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro u z hz
  obtain ⟨A,hA,hu⟩ := Subgroup.mem_map.mp u.property
  apply Subtype.ext
  change u.val = 1
  rw [← hu]
  have hz' : intToReal A • z = z := by
    change u.val • z = z at hz
    rw [← hu] at hz
    exact hz
  change realToProjective (intToReal A) = 1
  exact real_projective_eq_one_of_fixed_point (intToReal A) (intToReal_trace_ge_two A hA) z hz'

private theorem intToReal_neg (A : SL(2, ℤ)) : intToReal (-A) = -intToReal A := by
  apply Subtype.ext
  ext i j
  change ((-(A i j) : ℤ) : ℝ) = -((A i j : ℤ) : ℝ)
  exact Int.cast_neg _

/-- The effective level-six subgroup is discrete in the actual real
projective topology. The quotient identifies precisely the two signs. -/
theorem levelSix_projective_discrete : DiscreteTopology levelSixProjective := by
  let K := intToReal.range
  let : DiscreteTopology K := Matrix.SpecialLinearGroup.discreteSpecialLinearGroupIntRangeSL
  obtain ⟨U,hU,hPre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set K))
  have hUOne : (1 : SL(2, ℝ)) ∈ U := by
    change (1 : K) ∈ Subtype.val ⁻¹' U
    rw [hPre]
    exact mem_singleton _
  have hOnly (M : SL(2, ℝ)) (hMU : M ∈ U) (hMK : M ∈ K) : M = 1 := by
    have hh : (⟨M,hMK⟩ : K) ∈ Subtype.val ⁻¹' U := hMU
    rw [hPre] at hh
    exact congrArg Subtype.val (mem_singleton_iff.mp hh)
  let V := realToProjective '' U
  have hV : IsOpen V := QuotientGroup.isOpenMap_coe _ hU
  have hEq : Subtype.val ⁻¹' V = ({1} : Set levelSixProjective) := by
    ext a
    constructor
    · rintro ⟨B,hBU,hBa⟩
      obtain ⟨A,_,hAa⟩ := Subgroup.mem_map.mp a.property
      have hProj : realToProjective B = realToProjective (intToReal A) := hBa.trans hAa.symm
      have hBK : B ∈ K := by
        rcases WP.V5.Spectral.ActualCuspCountProof.sl_mk_eq_sign B (intToReal A) hProj with h | h
        · exact ⟨A,h.symm⟩
        · exact ⟨-A,(intToReal_neg A).trans h.symm⟩
      rw [hOnly B hBU hBK, map_one] at hBa
      exact mem_singleton_iff.mpr (Subtype.ext hBa.symm)
    · intro ha
      rw [mem_singleton_iff.mp ha]
      exact ⟨1,hUOne,map_one _⟩
  exact discreteTopology_of_isOpen_singleton_one (hEq ▸ hV.preimage continuous_subtype_val)

/-- The original effective deck group is torsion-free. A positive power
cannot decrease displacement for either nonelliptic trace case. -/
theorem levelSix_projective_torsionFree : WP.V5.Local.TorsionFree levelSixProjective := by
  intro a m hm hPower
  let : IsCancelSMul levelSixProjective ℍ := levelSix_projective_free
  let z := UpperHalfPlane.I
  apply IsCancelSMul.eq_one_of_smul (x := z)
  obtain ⟨A,hA,ha⟩ := Subgroup.mem_map.mp a.property
  let M := intToReal A
  have hProject : realToProjective M = (a : PSL(2, ℝ)) := ha
  have hMP : realToProjective (M ^ m) = 1 := by
    rw [map_pow, hProject]
    exact congrArg Subtype.val hPower
  have hFix : M ^ m • z = z := by
    rw [← WP.V5.Local.Representation.mk_smul]
    change realToProjective (M ^ m) • z = z
    rw [hMP, one_smul]
  have hDist : dist z (M • z) ≤ dist z (M ^ m • z) := by
    rcases lt_or_eq_of_le (intToReal_trace_ge_two A hA) with h | h
    · exact WP.Geometry.HyperbolicCompactCore.hyperbolic_displacement_le_pow M h m hm z
    · obtain ⟨P,q,hForm⟩ := WP.Geometry.HyperbolicMargulis.exists_signed_unipotent_frame M h.symm
      exact WP.Geometry.HyperbolicCusps.parabolic_displacement_le_pow P M q hForm m hm z
  rw [hFix, dist_self] at hDist
  have hM : M • z = z := (dist_eq_zero.mp (le_antisymm hDist dist_nonneg)).symm
  change (a : PSL(2, ℝ)) • z = z
  rw [← hProject]
  exact hM

/-- The same arithmetic example as an actual surface-group object. -/
def levelSixSurfaceGroup : WP.V5.Local.Representation.SurfaceGroup := by
  let : DiscreteTopology levelSixProjective := levelSix_projective_discrete
  exact ⟨⟨{toSubgroup := levelSixProjective, isClosed' := Subgroup.isClosed_of_discreteTopology}⟩,
    levelSix_projective_discrete, levelSix_projective_torsionFree⟩

/-- The unit translation gives a nonidentity trace-two element of the
same effective level-six group. -/
theorem levelSix_has_unit_parabolic : ∃ A : SL(2, ℤ),
    A ∈ CongruenceSubgroup.Gamma0 6 ∧ Matrix.trace A.val = 2 ∧
      realToProjective (intToReal A) ≠ 1 := by
  let A : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · apply CongruenceSubgroup.Gamma0_mem.mpr
    change ((0 : ℤ) : ZMod 6) = 0
    exact Int.cast_zero
  · norm_num [A, Matrix.trace_fin_two]
  · intro h
    have h01 : intToReal A 0 1 = 1 := by
      change ((1 : ℤ) : ℝ) = 1
      exact Int.cast_one
    have hh : realToProjective (intToReal A) = realToProjective 1 := h.trans (map_one _).symm
    rcases WP.V5.Spectral.ActualCuspCountProof.sl_mk_eq_sign (intToReal A) 1 hh with hEq | hEq <;>
      simp [hEq] at h01

end WP.V5.Spectral.CriticalScattering
