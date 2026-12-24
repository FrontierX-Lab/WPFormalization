import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.Dictionary

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open WP.External

theorem one_boundary_polynomial_proof (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g : ℕ) (hg : 1≤g) (L : ℝ) (hL : 0≤L) :
    wpVolume G g 1 (fun _ => L)=
      ∑ k ∈ Finset.range (3*g-2+1), boundaryA P g k*L^(2*k)/(2*k+1).factorial := by
  classical
  have hs : Stable g 1 := by unfold Stable; omega
  have hN : dimension g 1=3*g-2 := by unfold dimension; omega
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g 1 _ hs (fun _ => hL)]
  unfold boundaryVolumeModel
  apply Finset.sum_bij (fun d _ => d 0)
  · intro d hd
    have hdeg := (mem_degreeTuples_iff g 1 d).1 hd
    simp only [Fin.sum_univ_one,hN] at hdeg
    exact Finset.mem_range.mpr (by omega)
  · intro d hd e he hde
    funext i
    fin_cases i
    exact hde
  · intro k hk
    refine ⟨fun _ => k,?_,rfl⟩
    apply (mem_degreeTuples_iff g 1 _).2
    simpa only [Fin.sum_univ_one,hN] using (show k≤3*g-2 by have := Finset.mem_range.mp hk; omega)
  · intro d hd
    simp only [Fin.prod_univ_one,List.ofFn_succ,List.ofFn_zero]
    unfold boundaryA bracketB
    field_simp

end WP.V5.CoefficientsVolume
