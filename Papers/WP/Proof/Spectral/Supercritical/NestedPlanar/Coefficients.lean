import Papers.WP.Proof.RandomGeometry.PrimitivePlanarCoefficientIdentity
import Papers.WP.Proof.RandomGeometry.PrimitiveCoefficientRatio
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensityWeights
import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

/-! Exact original nested two-waist zero-boundary prefactor. The root uses
n-a-b+1 ends and the actual coefficient deficit a+b-1, including a+b=n. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry Set

/-- The genuine root ratio, with the remaining factorial exactly n. -/
lemma root_coefficient_identity (P:PsiTheory)(g n k:ℕ)
    (hg:2≤g)(hk:2≤k)(hkn:k≤n):
    (n.choose k:ℝ)*volumeModel P g (n-k+1)/volumeModel P g n=
      (n:ℝ)/((k.factorial:ℝ)*physicalP^(k-1))*
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n-k)/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
  have hV:0<volumeModel P 0 (k+1):=diagonal_volume_pos_nonempty P 0 (k+1) (by omega) (by unfold Stable;omega)
  apply mul_right_cancel₀ hV.ne'
  calc
    _=(n.choose k:ℝ)*volumeModel P 0 (k+1)*volumeModel P g (n-k+1)/volumeModel P g n:=by ring
    _=primitivePlanarWeight P k*((n:ℝ)/(2*Real.pi^2))*
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n-k)/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=primitive_planar_coefficient_identity P g n k hg hk hkn
    _=_:=by
      have he:k-1=k-2+1:=by omega
      unfold primitivePlanarWeight physicalP
      rw [he,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- Original labelled cusp allocation and actual root/cap volumes. Neither
a root coefficient ratio nor a nested-pair estimate is a source field. -/
def nestedPlanarPrefactor (P:PsiTheory)(g n a b:ℕ):ℝ:=
  (n.choose (a+b):ℝ)*((a+b).choose b:ℝ)*
    volumeModel P 0 (a+2)*volumeModel P 0 (b+1)*
    volumeModel P g (n-a-b+1)/volumeModel P g n

/-- Exact two-cap coefficient identity. The endpoint a+b=n has remaining
root index zero and is retained, not discarded by a positive-cusp shortcut. -/
lemma nested_prefactor_coefficient_identity (P:PsiTheory)(g n a b:ℕ)
    (hg:2≤g)(ha:1≤a)(hb:2≤b)(hab:a+b≤n):
    nestedPlanarPrefactor P g n a b=
      (n:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1)/
        ((a.factorial:ℝ)*(b.factorial:ℝ)*physicalP^(a+b-1))*
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n-(a+b))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)):=by
  have hroot:=root_coefficient_identity P g n (a+b) hg (by omega) hab
  generalize hr: (realCoeff (iteratedDeriv 1 (Phi P g)) (n-(a+b))/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))=rho at hroot ⊢
  have hfact:((a+b).factorial:ℝ)≠0:=by positivity
  have hP:physicalP≠0:=by unfold physicalP;positivity
  unfold nestedPlanarPrefactor
  rw [Nat.sub_sub]
  calc
    _=((n.choose (a+b):ℝ)*volumeModel P g (n-(a+b)+1)/volumeModel P g n)*
        ((a+b).choose b:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1):=by ring
    _=((n:ℝ)/(((a+b).factorial:ℝ)*physicalP^(a+b-1))*rho)*
        ((a+b).choose b:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1):=by rw [hroot]
    _=_:=by
      rw [Nat.cast_choose ℝ (show b≤a+b by omega),show a+b-b=a by omega]
      field_simp

end WP.V5.Stage1.NestedPlanar
