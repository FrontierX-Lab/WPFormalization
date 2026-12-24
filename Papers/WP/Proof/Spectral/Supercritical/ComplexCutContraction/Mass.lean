import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.TraceEnergy
import Mathlib.Analysis.Complex.Basic

/-! Exact complex squared-norm finite path and endpoint budgets, obtained
by adding the original real and imaginary inequalities before using energy.
No factor two is lost by separately bounding the two energies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.ComplexCutContraction
open WP.External WP.V5.Stage1.CutTreeContraction Finset
open scoped Classical
variable {n r:ℕ}

lemma contracted_mean_mass_bound_complex (D:MulticurveCutData n r)
    (root:Fin D.components)(m:Fin D.components→ℝ)(a:Fin D.components→ℂ)(hm:∀v,0≤ m v)
    (V:Finset (Fin D.components))(paths:Fin D.components→ List (CutStep r))(K:ℝ)
    (hp:∀v∈V,IsCutPath D root v (paths v))
    (hnd:∀v∈V,((paths v).map Prod.fst).Nodup)(hK:∀v∈V,((paths v).length:ℝ)≤ K):
    (∑v∈V,m v*‖a v-a root‖^2)≤
      K*∑e:Fin r,descendantMass D m V paths e*‖a (D.edgeVertex (e,1))-a (D.edgeVertex (e,0))‖^2:=by
  have hr:=contracted_mean_mass_bound D root m (fun v=>(a v).re) hm V paths K hp hnd hK
  have hi:=contracted_mean_mass_bound D root m (fun v=>(a v).im) hm V paths K hp hnd hK
  have hh:=add_le_add hr hi
  simpa only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    ←sq,mul_add,Finset.sum_add_distrib,edgeJump] using hh

lemma cut_endpoint_jump_sq_complex (D:MulticurveCutData n r)
    (a:Fin D.components→ℂ)(p q:Fin r→ℂ)(e:Fin r):
    ‖a (D.edgeVertex (e,1))-a (D.edgeVertex (e,0))‖^2≤2*‖p e-q e‖^2+
      4*(‖p e-a (D.edgeVertex (e,0))‖^2+‖q e-a (D.edgeVertex (e,1))‖^2):=by
  have hr:=cut_endpoint_jump_sq D (fun v=>(a v).re) (fun e=>(p e).re) (fun e=>(q e).re) e
  have hi:=cut_endpoint_jump_sq D (fun v=>(a v).im) (fun e=>(p e).im) (fun e=>(q e).im) e
  dsimp only [edgeJump] at hr hi
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,←sq]
  nlinarith

end WP.V5.Stage1.ComplexCutContraction
