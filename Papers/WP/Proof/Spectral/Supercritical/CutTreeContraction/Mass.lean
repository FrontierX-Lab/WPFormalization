import Papers.WP.Proof.Spectral.Supercritical.CutTreeContraction.Paths

/-! Actual finite cut path incidence and descendant masses. Finite Fubini
charges each physical edge exactly once per descendant, never per boundary slot. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutTreeContraction
open Finset
variable {n r:ℕ}

def pathEdges (p:List (CutStep r)):Finset (Fin r):=(p.map Prod.fst).toFinset

def descendantMass (D:WP.External.MulticurveCutData n r)(m:Fin D.components→ℝ)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))(e:Fin r):ℝ:=
  ∑v∈V,if e∈pathEdges (paths v) then m v else 0

def activeEdges (D:WP.External.MulticurveCutData n r)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r)):Finset (Fin r):=
  V.biUnion (fun v=>pathEdges (paths v))

lemma descendantMass_nonneg (D:WP.External.MulticurveCutData n r)(m:Fin D.components→ℝ)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))
    (hm:∀v,0≤ m v)(e:Fin r):0≤descendantMass D m V paths e:=by
  unfold descendantMass
  exact Finset.sum_nonneg fun v _=>by
    split_ifs
    · exact hm v
    · rfl

lemma descendantMass_mono (D:WP.External.MulticurveCutData n r)(m:Fin D.components→ℝ)
    {V U:Finset (Fin D.components)}(hVU:V⊆U)
    (paths:Fin D.components→List (CutStep r))(hm:∀v,0≤ m v)(e:Fin r):
    descendantMass D m V paths e≤descendantMass D m U paths e:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg hVU
  intro v _ _
  split_ifs
  · exact hm v
  · rfl

lemma descendantMass_eq_zero_off_active (D:WP.External.MulticurveCutData n r)
    (m:Fin D.components→ℝ)(V:Finset (Fin D.components))
    (paths:Fin D.components→List (CutStep r))(e:Fin r)(he:e∉activeEdges D V paths):
    descendantMass D m V paths e=0:=by
  apply Finset.sum_eq_zero
  intro v hv
  have h:e∉pathEdges (paths v):=by
    intro h
    exact he (Finset.mem_biUnion.mpr ⟨v,hv,h⟩)
  exact ite_eq_right h

/-- The actual edge descendant weights, computed by finite Fubini. -/
lemma descendantMass_fubini (D:WP.External.MulticurveCutData n r)(m:Fin D.components→ℝ)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))(q:Fin r→ℝ):
    (∑v∈V,m v*∑e∈pathEdges (paths v),q e)=
      ∑e:Fin r,descendantMass D m V paths e*q e:=by
  simp only [descendantMass,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  simp only [ite_mul,zero_mul]
  rw [←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The first contracting-branches inequality in Appendix J. All endpoints,
means and masses belong to the same literal original finite-cut record D. -/
theorem contracted_mean_mass_bound (D:WP.External.MulticurveCutData n r)
    (root:Fin D.components)(m a:Fin D.components→ℝ)(hm:∀v,0≤ m v)
    (V:Finset (Fin D.components))(paths:Fin D.components→List (CutStep r))(K:ℝ)
    (hp:∀v∈V,IsCutPath D root v (paths v))
    (hnd:∀v∈V,((paths v).map Prod.fst).Nodup)
    (hK:∀v∈V,((paths v).length:ℝ)≤K):
    (∑v∈V,m v*(a v-a root)^2)≤
      K*∑e:Fin r,descendantMass D m V paths e*edgeJump D a e^2:=by
  calc
    _≤∑v∈V,m v*(K*∑e∈pathEdges (paths v),edgeJump D a e^2):=by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (cut_path_squared_budget D a (hp v hv) (hnd v hv) K (hK v hv)) (hm v)
    _=K*∑v∈V,m v*∑e∈pathEdges (paths v),edgeJump D a e^2:=by
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _=_:=by rw [descendantMass_fubini]

end WP.V5.Stage1.CutTreeContraction
