import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Allocation
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LiteralIdentification
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar
open Set MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows

/-- One genuine physical boundary, in the original cusp-first cut order. -/
def oneBoundaryEnd (P : PsiTheory) (g m : ℕ) (L : ℝ) : ℝ :=
  boundaryVolumeModel P g (m+1) (Fin.append (fun _ : Fin m => 0) (fun _ : Fin 1 => L))

lemma end_first_lengths (m : ℕ) (L : ℝ) :
    (Fin.append (fun _ : Fin m => 0) (fun _ : Fin 1 => L)) ∘
      Equiv.swap (0 : Fin (m+1)) (Fin.last m)=
      extendBoundaryLengths (m+1) (fun _ : Fin 1 => L) := by
  funext i
  have hend (a : Fin (m+1)) :
      Fin.append (fun _ : Fin m => (0:ℝ)) (fun _ : Fin 1 => L) a=
        if a.val=m then L else 0 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Fin.append_left,Fin.val_castAdd]
      rw [ite_eq_right (by omega)]
    · have hj : j=0 := Subsingleton.elim _ _
      subst j
      simp
  simp only [Function.comp_apply,hend,extendBoundaryLengths]
  by_cases hi : i=0
  · subst i
    simp
  by_cases hl : i=Fin.last m
  · subst i
    have hm : m≠0 := by intro hm;subst m;exact hi (Fin.ext (by simp))
    simp [Ne.symm hm,show ¬m<1 by omega]
  have hv : i.val≠0 := by intro h;exact hi (Fin.ext h)
  have hvl : i.val≠m := by intro h;exact hl (Fin.ext h)
  simp [Equiv.swap_apply_of_ne_of_ne hi hl,hv,hvl]

/-- The scalar permutation is proved from the finite polynomial. This
asserts no relabelling of native ends, moduli points or FN charts. -/
lemma oneBoundaryEnd_eq_wpVolume (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g m : ℕ) (hs : Stable g (m+1)) (L : ℝ) (hL : 0≤L) :
    oneBoundaryEnd P g m L=
      wpVolume G g (m+1) (extendBoundaryLengths (m+1) (fun _ : Fin 1 => L)) := by
  have hnonneg : ∀i,0≤extendBoundaryLengths (m+1) (fun _ : Fin 1 => L) i := by
    intro i
    unfold extendBoundaryLengths
    split_ifs <;> positivity
  rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g (m+1) _ hs hnonneg]
  unfold oneBoundaryEnd
  rw [←end_first_lengths m L]
  exact (boundaryVolumeModel_equiv P g (m+1) _ _).symm

/-- Exact all-cusp physical density before the length Jacobian. -/
def planarCutDensity (P : PsiTheory) (g n : ℕ) (L : ℝ) : ℝ :=
  ∑k∈Finset.range (n+1), if 2≤k then
    (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
      oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L else 0

lemma single_star_integral_scalar (P : PsiTheory) (g n k : ℕ) (T : ℝ) :
    generalPlanarStarWindowIntegral P g n 1 (fun _ => k) (fun _ => Icc 0 T)=
      ∫L in Icc 0 T,oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L*L := by
  have hfun (x : Fin 1→ℝ) :
      generalPlanarStarVolumeIntegrand P g n 1 (fun _ => k) x*∏i,x i=
        oneBoundaryEnd P g (n-k) (x 0)*oneBoundaryEnd P 0 k (x 0)*(x 0) := by
    have hx : x=(fun _ => x 0) := by funext i;exact congrArg x (Subsingleton.elim i 0)
    rw [hx]
    dsimp only [generalPlanarStarVolumeIntegrand,generalPlanarStarRootLengths,
      generalPlanarStarLeafLengths,oneBoundaryEnd]
    rw [show (∑ _i : Fin 1,k)=k from Fin.sum_univ_one _]
    simp only [Fin.prod_univ_one]
  unfold generalPlanarStarWindowIntegral
  simp_rw [hfun]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he := (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm
  have ht := he.setIntegral_preimage_emb e.symm.measurableEmbedding
    (fun x : Fin 1→ℝ => oneBoundaryEnd P g (n-k) (x 0)*oneBoundaryEnd P 0 k (x 0)*(x 0))
    {x : Fin 1→ℝ | ∀i,x i∈Icc 0 T}
  simpa [e,MeasurableEquiv.piUnique,Equiv.piUnique,uniqueElim,Set.Icc] using ht.symm

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
/-- Complete original planar count mean is the finite physical cut density
integral, at every length; no small collar bound is used. -/
theorem all_planar_mean_density (hg : 2≤g) (T0 : ℝ) :
    (∫X : G.Moduli g n (fun _ => 0),(allPlanarCount H X T0 : ℝ) ∂wpProbability G g n)=
      ∫L in Icc 0 T0,L*planarCutDensity P g n L := by
  rw [all_planar_mean H T MI hg T0]
  have hi (k : ℕ) : IntegrableOn
      (fun L => oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L*L) (Icc 0 T0) := by
    apply ContinuousOn.integrableOn_Icc
    exact (show Continuous (fun L => oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L*L) by
      unfold oneBoundaryEnd boundaryVolumeModel
      fun_prop).continuousOn
  simp only [generalPlanarStarWindowCut,Fintype.sum_unique,Fintype.prod_unique,
    single_star_integral_scalar]
  calc
    _ = ∑k∈Finset.range (n+1),∫L in Icc 0 T0,
        L*(if 2≤k then (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
          oneBoundaryEnd P g (n-k) L*oneBoundaryEnd P 0 k L else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · rw [←integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun _ => by ring)
      · simp
    _ = _ := by
      unfold planarCutDensity
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum]
      intro k _
      split_ifs with hk
      · simpa only [mul_assoc,mul_left_comm,mul_comm] using
          (hi k).const_mul ((n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ)))
      · simp

end WP.V5.Stage1.PositivePlanar
