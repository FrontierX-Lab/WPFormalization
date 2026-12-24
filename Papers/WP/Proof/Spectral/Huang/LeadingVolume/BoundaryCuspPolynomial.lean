import Papers.WP.Proof.Marked.ActualCuspPolynomialHierarchy
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.BoundaryProfileExpansion
import Papers.WP.Proof.Volumes.BoundaryBoxBridge
import Papers.WP.Proof.HigherOrder.CanonicalSymmetryFromRemainder

/-! Every zero boundary forces its degree to be zero. The polynomial
dependence of the actual physical boundary coefficients follows from summing
the remaining fixed-degree cusp polynomials. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder WP.BoundaryConvolution

def physicalBoundaryComplexitySeries (P : PsiTheory) (p : ℕ) (L : Fin p → ℝ) : Series :=
  PowerSeries.mk (physicalBoundaryProfileCoefficient P p L)

set_option maxHeartbeats 800000 in
theorem physical_boundary_complexity_series_cusp_polynomial
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (k : ℕ) (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) (K : ℕ) :
    SeriesCuspPolynomialThrough
      (fun z => physicalBoundaryComplexitySeries P (z+k) (Fin.append (fun _ => 0) x)) K := by
  classical
  have hY : (0:ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl,y₀_pos.le⟩
  have hProfile := (actual_formal_cusp_polynomial_hierarchy P 0 hY K).1
  obtain ⟨_,_,_,_,_,_,hActual,_⟩ := actual_boundary_profile_expansion G
  intro i hi
  let f (z : ℕ) (d : Fin k → ℕ) :=
    profileCoefficient P 0 (List.ofFn d++List.replicate z 0) i*boundaryDegreeWeight k x d
  have hPoint (d : Fin k → ℕ) : ∃ q : Polynomial ℝ, q.natDegree ≤ i ∧
      ∀ z : ℕ, q.eval (z:ℝ) = f z d := by
    obtain ⟨p,hp,he⟩ := hProfile (List.ofFn d) i hi
    refine ⟨p*Polynomial.C (boundaryDegreeWeight k x d),?_,?_⟩
    · exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,add_zero] using hp)
    · intro z
      rw [Polynomial.eval_mul,Polynomial.eval_C,he]
      simp only [formalProfile,PowerSeries.coeff_mk,f]
  let emb (z : ℕ) (d : Fin k → ℕ) : Fin (z+k) → ℕ := Fin.append (fun _ => 0) d
  have hEmb (z : ℕ) : Function.Injective (emb z) := by
    intro a b h
    funext j
    simpa only [emb,Fin.append_right] using congrFun h (Fin.natAdd z j)
  let g (z : ℕ) (b : Fin (z+k) → ℕ) :=
    profileCoefficient P 0 (List.ofFn b) i*
      boundaryDegreeWeight (z+k) (Fin.append (fun _ => 0) x) b
  have hTerm (z : ℕ) (d : Fin k → ℕ) : g z (emb z d)=f z d := by
    have hrep : List.ofFn (fun _ : Fin z => (0:ℕ)) = List.replicate z 0 := by simp
    have hperm : (List.replicate z 0++List.ofFn d).Perm (List.ofFn d++List.replicate z 0) :=
      List.perm_append_comm
    have hsym : profileCoefficient P 0 (List.replicate z 0++List.ofFn d) i =
        profileCoefficient P 0 (List.ofFn d++List.replicate z 0) i := by
      have he := profileCoefficient_perm_of_recursiveRemainder P (canonical_uniform_recursive_remainders P)
        hperm
        (by simp only [List.length_append,List.length_replicate,List.length_ofFn]; omega) 0 hY
      exact congrFun he i
    have hw : boundaryDegreeWeight z (fun _ => 0) (fun _ => 0) = 1 := by
      have he : (fun _ : Fin z => (0:ℕ)) = 0 := by funext j; simp only [Pi.zero_apply]
      rw [boundaryDegreeWeight_zero_prefix,if_pos he]
    simp only [g,emb,f,boundaryDegreeWeight_append,hw,one_mul,List.ofFn_fin_append,hrep,hsym]
  have hSupport (z : ℕ) : Function.support (g z) ⊆ Set.range (emb z) := by
    intro b hb
    let u : Fin z → ℕ := fun j => b (Fin.castAdd k j)
    let v : Fin k → ℕ := fun j => b (Fin.natAdd z j)
    have he : Fin.append u v=b := Fin.append_castAdd_natAdd
    have hu : u=0 := by
      by_contra hne
      apply (Function.mem_support.mp hb)
      conv_lhs => rw [← he]
      simp only [g,boundaryDegreeWeight_append,boundaryDegreeWeight_zero_prefix,ite_eq_right hne,
        zero_mul,mul_zero]
    refine ⟨v,?_⟩
    have hz : u = fun _ => 0 := by rw [hu]; funext i; exact Pi.zero_apply i
    simpa only [emb,hz] using he
  have hsum (z : ℕ) : Summable (f z) := by
    have hp : 1 ≤ z+k := by omega
    have hL (j : Fin (z+k)) : 0 ≤ Fin.append (fun _ => 0) x j := by
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j
      · simp
      · simpa only [Fin.append_right] using hx t
    have hg : Summable (g z) := (hActual (z+k) hp _ hL i).1
    exact (hg.comp_injective (hEmb z)).congr (hTerm z)
  obtain ⟨q,hq,he⟩ := tsum_cusp_polynomial_of_nodes i f hPoint (fun z _ => hsum z)
  refine ⟨q,hq,?_⟩
  intro z
  rw [he]
  simp only [physicalBoundaryComplexitySeries,PowerSeries.coeff_mk,physicalBoundaryProfileCoefficient]
  change (∑' d, f z d) = ∑' b, g z b
  simp_rw [← hTerm]
  exact (hEmb z).tsum_eq (hSupport z)

end WP.V5.Spectral.LeadingPantsVolumeProof
