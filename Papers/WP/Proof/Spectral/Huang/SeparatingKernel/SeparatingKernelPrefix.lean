import Papers.WP.Proof.Spectral.Huang.SeparatingRetained.RetainedSeparatingSums
import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolume
import Papers.WP.Proof.Spectral.Huang.LocalRecords.FinitePrefixAlgebra

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset

/-- Actual small endpoint deficit. The side bit is retained separately. -/
def endpointDeficit {R n:ℕ}(e:AvailableRetainedEndpoint R n) : ℕ :=
  2*(e.val.2.val.1:ℕ)+(e.val.2.val.2:ℕ)-1

lemma endpoint_deficit_bounds {R n:ℕ}(e:AvailableRetainedEndpoint R n) :
    1 ≤ endpointDeficit e ∧ endpointDeficit e ≤ R := by
  have hs:=e.val.2.property.1
  have hd:=e.val.2.property.2
  unfold endpointDeficit
  omega

/-- Exact genus-independent label/small-volume prefactor. -/
def endpointPrefactor {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n)(x:ℝ) : ℝ :=
  (Nat.choose n e.val.2.val.2:ℝ)*endpointSmallBoundaryVolume G e x

def endpointPrefix {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n)(g:ℕ)(x:ℝ) : ℝ :=
  ((8*Real.pi^2)^(endpointDeficit e)*(g:ℝ)^(endpointDeficit e))⁻¹*
    ∑j∈range (R-endpointDeficit e+1),localShiftedCoefficient G n e.val.2.val.1
      (endpointDeficit e) (n-e.val.2.val.2) 1 (fun _=>x) j/(g:ℝ)^j

def separatingKernelCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R j:ℕ)(x:ℝ) : ℝ :=
  ∑e:AvailableRetainedEndpoint R n,endpointPrefactor G e x*
    (if endpointDeficit e ≤ j then ((8*Real.pi^2)^(endpointDeficit e))⁻¹*
      localShiftedCoefficient G n e.val.2.val.1 (endpointDeficit e) (n-e.val.2.val.2) 1
        (fun _=>x) (j-endpointDeficit e) else 0)

def separatingApproxKernel {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n R:ℕ)(x:ℝ) : ℝ :=
  ∑e:AvailableRetainedEndpoint R n,endpointPrefactor G e x*endpointPrefix G e g x

lemma separating_approx_prefix {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n R:ℕ)(x:ℝ) :
    separatingApproxKernel G g n R x=∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j := by
  classical
  exact weighted_prefix_sum R (fun e:AvailableRetainedEndpoint R n=>endpointDeficit e)
    (fun e=>(endpoint_deficit_bounds e).1) (fun e=>(endpoint_deficit_bounds e).2)
    (fun e=>(8*Real.pi^2)^(endpointDeficit e)) (fun e=>endpointPrefactor G e x) (g:ℝ)
    (fun e j=>localShiftedCoefficient G n e.val.2.val.1 (endpointDeficit e) (n-e.val.2.val.2) 1 (fun _=>x) j)

lemma endpoint_giant_is_local_ratio {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n)(g:ℕ)(x:ℝ) :
    endpointGiantBoundaryRatio G g e x=localShiftedRatio G n e.val.2.val.1
      (n-e.val.2.val.2) 1 (fun _=>x) g := rfl

/-- Exact actual separating-kernel remainder after genuine finite endpoint
reindexing, including both ordered placements and the full positive tail. -/
theorem actual_separating_kernel_remainder_identity {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P){R g n:ℕ}(hg:R+3 ≤ g)
    (hN:2*R<ambientFactorialIndex g n)(x:ℝ) :
    orderedSeparatingTail G g n 0 x-∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j =
      orderedSeparatingTail G g n (R+1) x+
        ∑e:AvailableRetainedEndpoint R n,endpointPrefactor G e x*
          (endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x) := by
  classical
  rw [orderedSeparatingTail_retained_split G hg hN x,←separating_approx_prefix]
  have he : retainedSeparatingEndpointSum G (n:=n) hg x-separatingApproxKernel G g n R x=
      ∑e:AvailableRetainedEndpoint R n,endpointPrefactor G e x*
        (endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x) := by
    unfold retainedSeparatingEndpointSum separatingApproxKernel
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    rw [retainedSeparatingWeight_factorization]
    unfold endpointPrefactor
    ring
  linarith

end WP.V5.Spectral.RetainedProof
