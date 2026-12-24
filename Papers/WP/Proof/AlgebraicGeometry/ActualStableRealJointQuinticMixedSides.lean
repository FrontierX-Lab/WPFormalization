import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticWideCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticMixedDouble

/-! Exact two-string contributions of the genus-two and genus-three sides. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal

variable (P : PsiTheory)

theorem cubic_double :
    defect P 3 [0,0,9] = 0 ∧
    defect P 3 [0,0,8,2] = 0 ∧
    defect P 3 [0,0,7,2,2] = -defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,7,3] = -defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,5,4,2] = 31 * defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,6,4] = defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,5,3,3] = -4 * defect P 3 [4,4] ∧
    defect P 3 [0,0,4,4,3] = 6 * defect P 3 [4,4] ∧
    defect P 3 [0,0,5,3,2,2] = -73 * defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,6,3,2] = -13 * defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,4,3,3,2] = -2 * defect P 3 [4,4] / 3 ∧
    defect P 3 [0,0,3,3,3,3] = -56 * defect P 3 [4,4] ∧
    defect P 3 [0,0,4,4,2,2] = 136 * defect P 3 [4,4] := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩ := cubic_strings P
  obtain ⟨_,_,u,v,w,x,y,z,t,r⟩ := Cubic.solved P (Cubic.measured_rows P)
  simp [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed] at u v w x y z t r
  have p := defect_perm P 3 [4,2,2,2] [2,2,2,4] (by decide)
  have q := defect_perm P 3 [3,3,2,2] [2,2,3,3] (by decide)
  have o := defect_perm P 3 [5,2,2] [2,2,5] (by decide)
  have n := defect_perm P 3 [4,3,2] [2,3,4] (by decide)
  have s := defect_perm P 3 [6,2] [2,6] (by decide)
  have ht := defect_perm P 3 [5,3] [3,5] (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [a,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [b,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [c,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [d,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [e,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [f,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [g,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [h,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [i,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [j,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [k,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [l,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]
  · linarith only [m,u,v,w,x,y,z,t,r,p,q,o,n,s,ht]

private theorem lower_string (d : List ℤ) :
    P.psi 2 (0 :: d) =
      ∑ i ∈ Finset.range d.length, P.psi 2 (d.set i (d[i]! - 1)) :=
  P.string 2 d (by unfold WP.Stable; omega)

private theorem lower_dilaton (d e : List ℤ) (he : e.Perm (1 :: d)) :
    P.psi 2 e = (2 + (d.length : ℝ)) * P.psi 2 d := by
  rw [P.symmetry 2 _ _ he,P.dilaton 2 d (by unfold WP.Stable; omega)]
  norm_num

private theorem lower_negative (d : List ℤ) : P.psi 2 (-1 :: d) = 0 :=
  P.vanish _ _ (.inr (.inl ⟨-1, by simp, by norm_num⟩))

theorem quadratic_double :
    P.psi 2 [0,0,6] = 1 / 1152 ∧
    P.psi 2 [0,0,5,2] = 1 / 90 ∧
    P.psi 2 [0,0,4,3] = 17 / 960 ∧
    P.psi 2 [0,0,4,2,2] = 7 / 48 ∧
    P.psi 2 [0,0,3,3,2] = 109 / 576 := by
  have he : P.psi 2 = WP.Analysis.DifferentialPolynomials.topologicalPsiTheory.psi 2 :=
    (Cutting.psi_through_two P (by decide)).symm.trans
      (Cutting.psi_through_two _ (by decide))
  have a : P.psi 2 [4] = 1 / 1152 := by rw [he,model_four]
  have b : P.psi 2 [2,3] = 29 / 5760 := by rw [he,model_pair]
  have c : P.psi 2 [2,2,2] = 7 / 240 := by rw [he,model_triple]
  have h₀ : P.psi 2 [3,2] = 29 / 5760 :=
    (P.symmetry 2 [3,2] [2,3] (List.Perm.swap _ _ [])).trans b
  have h0 := lower_dilaton P [4] [4,1] (by decide)
  have h1 := P.symmetry 2 [5,0] [0,5] (by decide)
  have h2 := lower_dilaton P [3,2] [3,1,2] (by decide)
  have h3 := lower_dilaton P [3,2] [3,2,1] (by decide)
  have h4 := P.symmetry 2 [4,0,2] [0,4,2] (by decide)
  have h5 := lower_dilaton P [4,1] [4,1,1] (by decide)
  have h6 := P.symmetry 2 [4,2,0] [0,4,2] (by decide)
  have h7 := lower_dilaton P [3,2] [1,3,2] (by decide)
  have h8 := lower_dilaton P [2,3] [2,3,1] (by decide)
  have h9 := P.symmetry 2 [3,3,0] [0,3,3] (by decide)
  norm_num [lower_string,Finset.sum_range_succ,lower_negative,a,b,c,h₀,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic
