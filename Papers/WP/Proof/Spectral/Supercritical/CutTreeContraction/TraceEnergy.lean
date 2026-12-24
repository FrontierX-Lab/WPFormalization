import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.Mass

/-! The explicit Appendix J endpoint-to-core-mean contraction. The input
trace and collar energy inequalities remain explicit analytic premises here;
they are not packaged as a source result field or an assumed spectrum law. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutTreeContraction
open Finset
variable {n r:ℕ}

lemma cut_endpoint_jump_sq (D:WP.External.MulticurveCutData n r)
    (a:Fin D.components→ℝ)(p q:Fin r→ℝ)(e:Fin r):
    edgeJump D a e^2≤2*(p e-q e)^2+
      4*((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2):=by
  unfold edgeJump
  nlinarith [sq_nonneg ((p e-q e)+(p e-a (D.edgeVertex (e,0)))-(q e-a (D.edgeVertex (e,1)))),
    sq_nonneg ((p e-a (D.edgeVertex (e,0)))+(q e-a (D.edgeVertex (e,1))))]

/-- Only active original edges need the nonretained rate threshold. Their
contracted descendant weights are bounded by the FULL actual descendant masses. -/
lemma contracted_descendant_rate_bound (D:WP.External.MulticurveCutData n r)
    (m:Fin D.components→ℝ)(hm:∀v,0≤ m v)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))
    (kappa:Fin r→ℝ)(hk:∀e,0≤kappa e)(tau:ℝ)(htau:0<tau)
    (hnr:∀e∈activeEdges D V paths,
      descendantMass D m univ paths e≤kappa e/tau)(e:Fin r):
    descendantMass D m V paths e≤kappa e/tau:=by
  by_cases he:e∈activeEdges D V paths
  · exact (descendantMass_mono D m (Finset.subset_univ V) paths hm e).trans (hnr e he)
  · rw [descendantMass_eq_zero_off_active D m V paths e he]
    exact div_nonneg (hk e) htau.le

/-- Endpoint traces and the genuine full-collar energy give the sharp
2/tau+4T branch energy budget, without a valence or boundary-count factor. -/
theorem contracted_edge_energy_bound (D:WP.External.MulticurveCutData n r)
    (m a:Fin D.components→ℝ)(hm:∀v,0≤ m v)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))
    (kappa p q:Fin r→ℝ)(hk:∀e,0≤kappa e)(tau T E:ℝ)(htau:0<tau)
    (hnr:∀e∈activeEdges D V paths,
      descendantMass D m univ paths e≤kappa e/tau)
    (hcollar:∑e:Fin r,kappa e*(p e-q e)^2≤E)
    (htrace:∑e:Fin r,descendantMass D m univ paths e*
      ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2)≤T*E):
    (∑e:Fin r,descendantMass D m V paths e*edgeJump D a e^2)≤(2/tau+4*T)*E:=by
  have hcap:=contracted_descendant_rate_bound D m hm V paths kappa hk tau htau hnr
  have htraceV:(∑e:Fin r,descendantMass D m V paths e*
      ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2))≤T*E:=by
    apply le_trans _ htrace
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_right
      (descendantMass_mono D m (Finset.subset_univ V) paths hm e) (by positivity)
  calc
    _≤∑e:Fin r,((2/tau)*kappa e*(p e-q e)^2+4*descendantMass D m V paths e*
        ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2)):=by
      apply Finset.sum_le_sum
      intro e _
      have hlocal:=mul_le_mul_of_nonneg_left (cut_endpoint_jump_sq D a p q e)
        (descendantMass_nonneg D m V paths hm e)
      have hrate:=mul_le_mul_of_nonneg_right (hcap e) (sq_nonneg (p e-q e))
      simp only [div_eq_mul_inv] at hrate ⊢
      nlinarith
    _=(2/tau)*(∑e:Fin r,kappa e*(p e-q e)^2)+
        4*(∑e:Fin r,descendantMass D m V paths e*
          ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2)):=by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> ring
    _≤(2/tau)*E+4*(T*E):=by
      exact add_le_add (mul_le_mul_of_nonneg_left hcollar (by positivity))
        (mul_le_mul_of_nonneg_left htraceV (by norm_num))
    _=_:=by ring

/-- Literal Appendix J contracted-core mass estimate with its original
constant 2K/tau+4KT, on the SAME D/root/physical masses/means and original
edge endpoints. The empty family and K=0 remain included. -/
theorem actual_cut_contracted_mean_energy (D:WP.External.MulticurveCutData n r)
    (root:Fin D.components)(m a:Fin D.components→ℝ)(hm:∀v,0≤ m v)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))(K:ℝ)(hK0:0≤K)
    (hp:∀v∈V,IsCutPath D root v (paths v))
    (hnd:∀v∈V,((paths v).map Prod.fst).Nodup)(hK:∀v∈V,((paths v).length:ℝ)≤K)
    (kappa p q:Fin r→ℝ)(hk:∀e,0≤kappa e)(tau T E:ℝ)(htau:0<tau)
    (hnr:∀e∈activeEdges D V paths,
      descendantMass D m univ paths e≤kappa e/tau)
    (hcollar:∑e:Fin r,kappa e*(p e-q e)^2≤E)
    (htrace:∑e:Fin r,descendantMass D m univ paths e*
      ((p e-a (D.edgeVertex (e,0)))^2+(q e-a (D.edgeVertex (e,1)))^2)≤T*E):
    (∑v∈V,m v*(a v-a root)^2)≤(2*K/tau+4*K*T)*E:=by
  have hpath:=contracted_mean_mass_bound D root m a hm V paths K hp hnd hK
  have hedge:=contracted_edge_energy_bound D m a hm V paths kappa p q hk tau T E htau hnr hcollar htrace
  have h:=hpath.trans (mul_le_mul_of_nonneg_left hedge hK0)
  convert h using 1; ring

end WP.V5.Stage1.CutTreeContraction
