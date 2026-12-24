import Papers.WP.Proof.Spectral.Funnel.WordDefinitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelWordProof
open WP.V5.Task2.CriticalMoving
open scoped MatrixGroups

lemma parabolicA_zpow (w : ℝ) (m : ℤ) :
    parabolicA w^m=parabolicA ((m:ℝ)*w) := by
  let h : Multiplicative ℝ →* SL(2,ℝ) :=
    { toFun := fun u=>parabolicA u.toAdd
      map_one' := by
        apply Subtype.ext
        change !![1,0;0,1]=(1:Matrix (Fin 2) (Fin 2) ℝ)
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num
      map_mul' := by
        intro u v
        apply Subtype.ext
        change !![1,u.toAdd+v.toAdd;0,1]=!![1,u.toAdd;0,1]*!![1,v.toAdd;0,1]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
        ring }
  have hh:=(h.map_zpow (Multiplicative.ofAdd w) m).symm
  change parabolicA w^m=parabolicA (m • w) at hh
  simpa only [zsmul_eq_mul] using hh

lemma parabolicB_zpow (w : ℝ) (m : ℤ) :
    parabolicB w^m=parabolicB ((m:ℝ)*w) := by
  let h : Multiplicative ℝ →* SL(2,ℝ) :=
    { toFun := fun u=>parabolicB u.toAdd
      map_one' := by
        apply Subtype.ext
        change !![1,0;-(0:ℝ),1]=(1:Matrix (Fin 2) (Fin 2) ℝ)
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num
      map_mul' := by
        intro u v
        apply Subtype.ext
        change !![1,0;-(u.toAdd+v.toAdd),1]=!![1,0;-u.toAdd,1]*!![1,0;-v.toAdd,1]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
        ring }
  have hh:=(h.map_zpow (Multiplicative.ofAdd w) m).symm
  change parabolicB w^m=parabolicB (m • w) at hh
  simpa only [zsmul_eq_mul] using hh

end WP.V5.Spectral.FunnelWordProof
