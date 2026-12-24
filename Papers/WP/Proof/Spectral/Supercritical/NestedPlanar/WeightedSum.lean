import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Uniform
import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.CompactSeries
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

/-! The complete original nested two-cap prefactor sum. Both cap types run
through the actual cusp budget, with a>=1, b>=2 and a+b=n retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseM2 Set
open scoped Classical

def nestedWeightedPrefactorSum (P:PsiTheory)(g n:ℕ):ℝ:=
  ∑j:Fin n,∑k:Fin n,
    if j.val+1+(k.val+2)≤n then
      nestedPlanarPrefactor P g n (j.val+1) (k.val+2)*
        (((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2)
    else 0

lemma nested_prefactor_nonneg (P:PsiTheory)(g n a b:ℕ)(hn:1≤n):
    0≤nestedPlanarPrefactor P g n a b:=by
  unfold nestedPlanarPrefactor
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (volumeModel_nonneg_nonempty P 0 (a+2) (by omega)))
    (volumeModel_nonneg_nonempty P 0 (b+1) (by omega)))
    (volumeModel_nonneg_nonempty P g (n-a-b+1) (by omega)))
    (volumeModel_nonneg_nonempty P g n hn)

lemma nested_weighted_prefactor_sum_nonneg (P:PsiTheory)(g n:ℕ)(hn:1≤n):
    0≤nestedWeightedPrefactorSum P g n:=by
  unfold nestedWeightedPrefactorSum
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact mul_nonneg (nested_prefactor_nonneg P g n _ _ hn) (by positivity)
  · exact le_rfl

/-- ONE threshold and ONE bound precede ALL g,n and ALL cusp allocations.
The right side keeps the full x^2 gain uniformly down to the saddle endpoint. -/
theorem actual_nested_weighted_prefactor_sum (P:PsiTheory)(M:ℝ)(hM:0<M):
    ∃A B:ℝ,0<A ∧ 0<B ∧∀g n:ℕ,2≤g→1≤n→(n:ℝ)≤M*(g:ℝ)→
      A≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ)→
      nestedWeightedPrefactorSum P g n≤B*(n:ℝ)*(primitiveSaddleX g n)^2:=by
  obtain ⟨z,hz,hcompact⟩:=bounded_density_saddle_compact M hM
  obtain ⟨A,hA,hpref⟩:=actual_nested_prefactor_upper P
  obtain ⟨B,hB,hsum⟩:=compact_nested_weight_sum P z hz
  have hP:0<physicalP:=by unfold physicalP;positivity
  refine ⟨A,3*B/(4*physicalP^2),hA,by positivity,?_⟩
  intro g n hg hn hden hsize
  let x:=primitiveSaddleX g n
  let F:ℝ:=3*(n:ℝ)*x^2/(4*physicalP^2)
  have hF:0≤F:=by dsimp [F];positivity
  have hx:x∈Icc (0:ℝ) z:=hcompact g n hg hn hden
  calc
    _≤∑j:Fin n,∑k:Fin n,F*((j.val:ℝ)+2)*
        (((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2)*
        generalPlanarTypeWeight P (j.val+2) x*generalPlanarTypeWeight P (k.val+2) x:=by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      split_ifs with hab
      · have hh:=hpref g n hg hsize (j.val+1) (k.val+2) (by omega) (by omega) hab
        have hc:=mul_le_mul_of_nonneg_right hh
          (show 0≤(((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2) by positivity)
        convert hc using 1;push_cast;dsimp [F,x];ring
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hF (by positivity)) (by positivity))
          (general_planar_type_weight_nonneg P _ x hx.1))
          (general_planar_type_weight_nonneg P _ x hx.1)
    _=F*(∑j:Fin n,∑k:Fin n,((j.val:ℝ)+2)*
        (((k.val:ℝ)+1)^2+((j.val:ℝ)+(k.val:ℝ)+2)^2)*
        generalPlanarTypeWeight P (j.val+2) x*generalPlanarTypeWeight P (k.val+2) x):=by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _≤F*B:=mul_le_mul_of_nonneg_left (hsum x hx n n) hF
    _=_:=by dsimp [F,x];ring

end WP.V5.Stage1.NestedPlanar
