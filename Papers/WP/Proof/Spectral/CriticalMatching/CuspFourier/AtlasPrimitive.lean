import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Geometry.ActualCuspAnnuli
import Papers.WP.Proof.Geometry.ActualCuspArea

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspFourier
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2,ℝ))
variable (C : Cusps.CuspAtlas Γ)

/-- The SAME atlas supplies a genuine period-one signed SL frame; either
trace sign is retained. -/
theorem atlas_generator_signed_frame (j : Fin C.count) :
    inFrame (C.scaling j) (C.generator j)=unipotent 1 ∨
      inFrame (C.scaling j) (C.generator j)=-unipotent 1 := by
  have he : inFrame (C.scaling j) (C.generator j)=
      if C.positiveSign j then parabolicA 1 else Cusps.minusIdentity * parabolicA 1 := by
    rw [inFrame,C.conjugacy]
    group
  have hplus : parabolicA 1=unipotent 1 := rfl
  have hminus : Cusps.minusIdentity * parabolicA 1= -unipotent 1 := by
    apply Subtype.ext
    change ((!![-1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ)*!![1,1;0,1])= -!![1,1;0,1]
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  cases hsign : C.positiveSign j
  · exact Or.inr (he.trans (by simpa only [hsign,Bool.false_eq_true,ite_false] using hminus))
  · exact Or.inl (he.trans (by simpa only [hsign,ite_true] using hplus))

/-- A normalized atlas generator is nonidentity in the SAME group. -/
theorem atlas_generator_ne_one (j : Fin C.count) : C.generator j≠1 := by
  intro h
  have hf := atlas_generator_signed_frame Γ C j
  rw [h] at hf
  simp only [Subgroup.coe_one,inFrame,mul_one,inv_mul_cancel] at hf
  rcases hf with hf | hf
  · have hv:=congrArg (fun g : SL(2,ℝ) => g 0 1) hf
    change (0:ℝ)=1 at hv
    norm_num at hv
  · have hv:=congrArg (fun g : SL(2,ℝ) => g 0 1) hf
    change (0:ℝ)= -1 at hv
    norm_num at hv

/-- The atlas maximal-parabolic stabilizer implies genuine ambient
primitivity, not merely primitivity within a chosen cyclic subgroup. -/
theorem atlas_generator_primitive (j : Fin C.count) : C.generator j∈primitiveParabolics Γ := by
  have hf := atlas_generator_signed_frame Γ C j
  refine ⟨atlas_generator_ne_one Γ C j,?_,?_⟩
  · rw [←trace_inFrame (C.scaling j) (C.generator j)]
    exact signed_unipotent_abs_trace _ 1 hf
  · intro η m hm hroot
    have hc : Commute (C.generator j) η := by
      rw [←hroot]
      exact (Commute.self_pow η m).symm
    have hcf : Commute (inFrame (C.scaling j) (C.generator j)) (inFrame (C.scaling j) η) := by
      simpa only [inFrame,MulAut.conj_apply,inv_inv] using! (hc.map Γ.subtype).map (MulAut.conj (C.scaling j)⁻¹)
    obtain ⟨q,hq⟩ := signed_unipotent_of_commute_signed _ _ 1 (by norm_num) hf hcf
    have hlower : (inFrame (C.scaling j) η) 1 0=0 := by
      rcases hq with hq | hq
      · rw [hq];rfl
      · rw [hq];change -(0:ℝ)=0;norm_num
    obtain ⟨k,hk⟩ := (C.stabilizer j η).mp hlower
    have he : (C.generator j)^(k*(m:ℤ))=C.generator j := by
      simpa only [hk,←zpow_natCast,←zpow_mul] using hroot
    have hcoord := congrArg (fun a : Γ => (cuspCoordinates (C.scaling j)
      ((a:SL(2,ℝ)) • UpperHalfPlane.I)).1) he
    change (cuspCoordinates (C.scaling j)
      (((C.generator j:Γ):SL(2,ℝ))^(k*(m:ℤ)) • UpperHalfPlane.I)).1=_ at hcoord
    rw [cuspCoordinates_zpow (C.scaling j) (C.generator j) 1 hf,
      cuspCoordinates_smul (C.scaling j) (C.generator j) 1 hf] at hcoord
    have heq : (k:ℝ)*(m:ℝ)=1 := by
      norm_num only [Int.cast_mul,Int.cast_natCast,mul_one] at hcoord
      linarith
    have hmR : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    by_cases hk0 : k ≤ 0
    · have hkR : (k:ℝ) ≤ 0 := by exact_mod_cast hk0
      nlinarith
    · have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      nlinarith

end WP.V5.Stage1.CuspFourier
