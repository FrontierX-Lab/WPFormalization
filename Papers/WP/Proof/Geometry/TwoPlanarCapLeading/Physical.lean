import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.CauchyKernel
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.BoundaryGraph

/-- Root keeps both original physical boundaries after the zero cusps. -/
def rootEnd (P : PsiTheory) (g m : ℕ) (R : Fin 2→ℝ) : ℝ :=
  boundaryVolumeModel P g (m+2) (Fin.append (fun _ : Fin m => 0) R)

lemma root_coefficient_end (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g m : ℕ) (hg : 2≤ g) (R : Fin 2→ℝ) (hR : ∀i,0≤ R i) :
    boundaryCoefficient P G g 2 R m=
      rootEnd P g m R/((2*Real.pi^2)^(dimension g (m+2))*(m.factorial : ℝ)) := by
  have hs : Stable g (2+m) := by unfold Stable;omega
  have hV : wpVolume G g (2+m) (extendBoundaryLengths (2+m) R)=rootEnd P g m R := by
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g (2+m) _ hs
      (WP.V5.CoefficientsVolume.extended_lengths_nonnegative 2 (2+m) R hR),
      WP.V5.CoefficientsVolume.extended_lengths_append]
    exact (boundaryVolumeModel_zero_prefix_eq_suffix P g m 2 R).symm
  rw [boundaryCoefficient,ite_eq_left hs,hV,show 2+m=m+2 by omega]

/-- Literal physical ordered cap allocation. All overflow terms have their
original zero descending factorial; no allocation is deleted by convention. -/
def physicalTerm (P : PsiTheory) (g n k l : ℕ) (R : Fin 2→ℝ) : ℝ :=
  (n.descFactorial (k+l) : ℝ)/(volumeModel P g n*(k.factorial : ℝ)*(l.factorial : ℝ))*
    rootEnd P g (n-(k+l)) R*oneBoundaryEnd P 0 k (R 0)*oneBoundaryEnd P 0 l (R 1)

def cutDensity (P : PsiTheory) (g n : ℕ) (R : Fin 2→ℝ) : ℝ :=
  ∑k∈Finset.range (n+1),∑l∈Finset.range (n+1),
    if 2≤ k ∧ 2≤ l then physicalTerm P g n k l R else 0

lemma physicalTerm_overflow (P : PsiTheory) (g n k l : ℕ) (R : Fin 2→ℝ) (h : n< k+l) :
    physicalTerm P g n k l R=0 := by
  simp only [physicalTerm,Nat.descFactorial_of_lt h,Nat.cast_zero,zero_div,zero_mul]

/-- Exact source P^(-2) and n/(parent coefficient) cancellation, retaining
BOTH cap factorials and the actual two-boundary root. -/
lemma physicalTerm_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k l : ℕ) (hg : 2≤ g) (hn : 1≤ n) (hk : 2≤ k) (hl : 2≤ l) (hkl : k+l≤ n)
    (R : Fin 2→ℝ) (hR : ∀i,0≤ R i) :
    physicalTerm P g n k l R=
      (n : ℝ)/((2*Real.pi^2)^2*realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))*
        (boundaryCoefficient P G 0 1 (fun _ => R 0) k*
          boundaryCoefficient P G 0 1 (fun _ => R 1) l*
            boundaryCoefficient P G g 2 R (n-(k+l))) := by
  have hs : Stable g n := by unfold Stable;omega
  have hsc0 : Stable 0 (k+1) := by unfold Stable;omega
  have hsc1 : Stable 0 (l+1) := by unfold Stable;omega
  rw [boundary_coefficient_end P G 0 k hsc0 (R 0) (hR 0),
    boundary_coefficient_end P G 0 l hsc1 (R 1) (hR 1),root_coefficient_end P G g _ hg R hR,
    parent_coefficient_geometric P G g n hn hs,WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
  have hdim : dimension g n=dimension g (n-(k+l)+2)+dimension 0 (k+1)+dimension 0 (l+1)+2 := by
    unfold dimension;omega
  have hpow : (2*Real.pi^2)^(dimension g n)=
      (2*Real.pi^2)^(dimension g (n-(k+l)+2))*(2*Real.pi^2)^(dimension 0 (k+1))*
        (2*Real.pi^2)^(dimension 0 (l+1))*(2*Real.pi^2)^2 := by
    rw [hdim,pow_add,pow_add,pow_add]
  have hV : volumeModel P g n≠0 := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn).ne'
  have hp : (2*Real.pi^2 : ℝ)≠0 := by positivity
  have hfact : ((n-(k+l)).factorial : ℝ)*(n.descFactorial (k+l) : ℝ)=
      (n : ℝ)*((n-1).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial hkl
    have hnf : n.factorial=n*(n-1).factorial := by
      cases n with
      | zero => omega
      | succ n => simp only [Nat.factorial_succ,Nat.add_sub_cancel]
    rw [hnf] at h
    exact_mod_cast h
  unfold physicalTerm
  rw [hpow]
  field_simp [hV,hp]
  nlinarith [congrArg (fun t : ℝ => t*rootEnd P g (n-(k+l)) R*
    oneBoundaryEnd P 0 k (R 0)*oneBoundaryEnd P 0 l (R 1)) hfact]

end WP.V5.Stage1.TwoPlanarCaps
