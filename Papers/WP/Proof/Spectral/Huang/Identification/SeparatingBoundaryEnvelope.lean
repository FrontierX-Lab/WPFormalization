import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects
import Papers.WP.Proof.Spectral.Huang.RawUpper.SeparatingTailDefinitions

noncomputable section
universe u v
namespace WP.V5.Spectral.CoefficientIdentification
open WP WP.External Finset Real

lemma one_boundary_zero_lengths (a:ℕ) :
    Fin.append (fun _ : Fin a=>(0:ℝ)) (fun _ : Fin 1=>0)=(fun _ : Fin (a+1)=>0) := by
  funext i
  refine Fin.addCases (fun j=>by simp) (fun j=>by simp) i

/-- Actual two-boundary volume growth gives one exp(x) factor in each genuine
ordered separating summand, including stable terminal components. -/
lemma actual_separating_weight_boundary_upper {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {g n:ℕ}(q:SeparatingAllocation g n)(x:ℝ)(hx:0 ≤ x) :
    separatingWeight G q x ≤ separatingWeight G q 0*exp x := by
  have hsl:Stable q.val.1 (q.val.2+1):=by have h:=q.property.1;unfold Stable;omega
  have hsr:Stable (g-q.val.1) (n-q.val.2+1):=by have h:=q.property.2;unfold Stable;omega
  have lengths_nonneg (a:ℕ) : ∀i,0 ≤ Fin.append (fun _ : Fin a=>(0:ℝ)) (fun _ : Fin 1=>x) i:=by
    intro i
    refine Fin.addCases (fun j=>by simp) (fun j=>by simpa using hx) i
  have lengths_sum (a:ℕ) : (∑i,Fin.append (fun _ : Fin a=>(0:ℝ)) (fun _ : Fin 1=>x) i)=x:=by
    rw [Fin.sum_univ_add]
    simp
  have hl:=actual_stable_boundary_upper G q.val.1 (q.val.2+1) hsl (by omega)
    (Fin.append (fun _ : Fin q.val.2=>0) (fun _ : Fin 1=>x)) (lengths_nonneg _)
  have hr:=actual_stable_boundary_upper G (g-q.val.1) (n-q.val.2+1) hsr (by omega)
    (Fin.append (fun _ : Fin (n-q.val.2)=>0) (fun _ : Fin 1=>x)) (lengths_nonneg _)
  rw [lengths_sum] at hl hr
  have hp:=mul_le_mul hl hr (by unfold wpVolume;positivity) (by unfold cuspVolume wpVolume;positivity)
  have hnum:=mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ (Nat.choose n q.val.2:ℝ) by positivity)
  have hden:0 ≤ cuspVolume G g n:=by unfold cuspVolume wpVolume;positivity
  have hbound:=div_le_div_of_nonneg_right hnum hden
  have he:exp (x/2)*exp (x/2)=exp x:=by rw [←exp_add];congr 1;ring
  have hz:separatingWeight G q 0=(Nat.choose n q.val.2:ℝ)*
      (cuspVolume G q.val.1 (q.val.2+1)*cuspVolume G (g-q.val.1) (n-q.val.2+1))/cuspVolume G g n:=by
    unfold separatingWeight
    rw [one_boundary_zero_lengths,one_boundary_zero_lengths]
    rfl
  rw [hz]
  unfold separatingWeight
  calc
    _ ≤ (Nat.choose n q.val.2:ℝ)*((cuspVolume G q.val.1 (q.val.2+1)*exp (x/2))*
        (cuspVolume G (g-q.val.1) (n-q.val.2+1)*exp (x/2)))/cuspVolume G g n:=hbound
    _ = ((Nat.choose n q.val.2:ℝ)*(cuspVolume G q.val.1 (q.val.2+1)*
        cuspVolume G (g-q.val.1) (n-q.val.2+1))/cuspVolume G g n)*(exp (x/2)*exp (x/2)):=by ring
    _ = _:=by rw [he]

lemma actual_ordered_separating_boundary_upper {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n r:ℕ)(x:ℝ)(hx:0 ≤ x) :
    orderedSeparatingTail G g n r x ≤ orderedSeparatingTail G g n r 0*exp x := by
  unfold orderedSeparatingTail
  rw [sum_mul]
  apply sum_le_sum
  intro q hq
  by_cases hr:r ≤ separatingDeficit q
  · simpa only [ite_eq_left hr] using actual_separating_weight_boundary_upper G q x hx
  · simp only [ite_eq_right hr,zero_mul,le_refl]

end WP.V5.Spectral.CoefficientIdentification
