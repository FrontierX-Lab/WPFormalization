import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Coefficients

/-! The exact x^3 gain in the two planar coefficient factors. Its proof is
algebra on the original V0 volumes and w_k, including low-density limits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry

lemma middle_weight_identity (P:PsiTheory)(a:ℕ)(ha:1≤a)(x:ℝ):
    volumeModel P 0 (a+2)*x^a/((a.factorial:ℝ)*physicalP^(a-1))=
      (x/2)*((a:ℝ)+1)*generalPlanarTypeWeight P (a+1) x:=by
  rw [generalPlanarTypeWeight,ite_eq_left (by omega :2≤a+1)]
  unfold primitivePlanarWeight physicalP
  rw [show a+1-2=a-1 by omega,Nat.factorial_succ]
  push_cast
  have hp:x^a=x^(a-1)*x:=(congrArg (fun j:ℕ=>x^j) (show a=a-1+1 by omega)).trans (pow_succ x (a-1))
  rw [hp]
  field_simp

lemma inner_weight_identity (P:PsiTheory)(b:ℕ)(hb:2≤b)(x:ℝ):
    volumeModel P 0 (b+1)*x^b/((b.factorial:ℝ)*physicalP^(b-2))=
      (x^2/2)*generalPlanarTypeWeight P b x:=by
  rw [generalPlanarTypeWeight,ite_eq_left hb]
  unfold primitivePlanarWeight physicalP
  have hp:x^b=x^(b-2)*x^2:=(congrArg (fun j:ℕ=>x^j) (show b=b-2+2 by omega)).trans (pow_add x (b-2) 2)
  rw [hp]
  ring

/-- Algebraic normalization retains the complete third-order zero before
cancelling the actual positive saddle x. No positive lower bound on x is used. -/
lemma nested_weight_product_identity (P:PsiTheory)(n a b:ℕ)(ha:1≤a)(hb:2≤b)
    (x:ℝ)(hx:0<x):
    (n:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1)/
      ((a.factorial:ℝ)*(b.factorial:ℝ)*physicalP^(a+b-1))*x^(a+b-1)=
      ((n:ℝ)*x^2/(4*physicalP^2))*((a:ℝ)+1)*
        generalPlanarTypeWeight P (a+1) x*generalPlanarTypeWeight P b x:=by
  have hP:physicalP≠0:=by unfold physicalP;positivity
  have hxa:x^a=x^(a-1)*x:=(congrArg (fun j:ℕ=>x^j) (show a=a-1+1 by omega)).trans (pow_succ x (a-1))
  have hxb:x^b=x^(b-2)*x^2:=(congrArg (fun j:ℕ=>x^j) (show b=b-2+2 by omega)).trans (pow_add x (b-2) 2)
  calc
    _=((n:ℝ)/(physicalP^2*x))*
        (volumeModel P 0 (a+2)*x^a/((a.factorial:ℝ)*physicalP^(a-1)))*
        (volumeModel P 0 (b+1)*x^b/((b.factorial:ℝ)*physicalP^(b-2))):=by
      rw [show a+b-1=(a-1)+(b-2)+2 by omega,pow_add,pow_add,hxa,hxb]
      field_simp
      ring
    _=((n:ℝ)/(physicalP^2*x))*((x/2)*((a:ℝ)+1)*generalPlanarTypeWeight P (a+1) x)*
        ((x^2/2)*generalPlanarTypeWeight P b x):=by rw [middle_weight_identity P a ha,inner_weight_identity P b hb]
    _=_:=by
      field_simp
      ring

end WP.V5.Stage1.NestedPlanar
