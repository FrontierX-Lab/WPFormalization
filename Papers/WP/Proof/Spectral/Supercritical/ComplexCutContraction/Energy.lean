import Papers.WP.Proof.Spectral.Supercritical.ComplexCutContraction.Mass

/-! Full complex collar/trace contraction with the original coefficients2,4.
The real and imaginary parts were added BEFORE the two energy inequalities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.ComplexCutContraction
open WP.External WP.V5.Stage1.CutTreeContraction Finset
open scoped Classical
variable {n r:ℕ}

theorem contracted_edge_energy_bound_complex (D:WP.External.MulticurveCutData n r)
    (m:Fin D.components→ℝ)(a:Fin D.components→ℂ)(hm:∀v,0≤ m v)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))
    (kappa:Fin r→ℝ)(p q:Fin r→ℂ)(hk:∀e,0≤kappa e)(tau T E:ℝ)(htau:0<tau)
    (hnr:∀e∈activeEdges D V paths,
      descendantMass D m univ paths e≤kappa e/tau)
    (hcollar:∑e:Fin r,kappa e*‖p e-q e‖^2≤E)
    (htrace:∑e:Fin r,descendantMass D m univ paths e*
      (‖p e-a (D.edgeVertex (e,0))‖^2+‖q e-a (D.edgeVertex (e,1))‖^2)≤T*E):
    (∑e:Fin r,descendantMass D m V paths e*‖a (D.edgeVertex (e,1))-a (D.edgeVertex (e,0))‖^2)≤(2/tau+4*T)*E:=by
  have hcap:=contracted_descendant_rate_bound D m hm V paths kappa hk tau htau hnr
  have htraceV:(∑e:Fin r,descendantMass D m V paths e*
      (‖p e-a (D.edgeVertex (e,0))‖^2+‖q e-a (D.edgeVertex (e,1))‖^2))≤T*E:=by
    apply le_trans _ htrace
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right
      (descendantMass_mono D m (Finset.subset_univ V) paths hm e) (by positivity)
  calc
    _≤∑e:Fin r,((2/tau)*kappa e*‖p e-q e‖^2+4*descendantMass D m V paths e*
        (‖p e-a (D.edgeVertex (e,0))‖^2+‖q e-a (D.edgeVertex (e,1))‖^2)):=by
      apply Finset.sum_le_sum
      intro e _
      have hlocal:=mul_le_mul_of_nonneg_left (cut_endpoint_jump_sq_complex D a p q e)
        (descendantMass_nonneg D m V paths hm e)
      have hrate:=mul_le_mul_of_nonneg_right (hcap e) (sq_nonneg ‖p e-q e‖)
      simp only [div_eq_mul_inv] at hrate ⊢
      nlinarith
    _=(2/tau)*(∑e:Fin r,kappa e*‖p e-q e‖^2)+
        4*(∑e:Fin r,descendantMass D m V paths e*
          (‖p e-a (D.edgeVertex (e,0))‖^2+‖q e-a (D.edgeVertex (e,1))‖^2)):=by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> ring
    _≤(2/tau)*E+4*(T*E):=by
      exact add_le_add (mul_le_mul_of_nonneg_left hcollar (by positivity))
        (mul_le_mul_of_nonneg_left htraceV (by norm_num))
    _=_:=by ring


end WP.V5.Stage1.ComplexCutContraction
