import Papers.WP.Proof.Spectral.Huang.LocalRecords.OneRecordError
import Papers.WP.Proof.Spectral.Huang.LocalRecords.FinitePrefixAlgebra
import Papers.WP.Proof.Spectral.Huang.Records.UnabsorbedRecordBridge

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset

/-- Literal finite shifted-volume prefix for one actual retained record. -/
def recordPrefix {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} {p:CarrierPattern k} {h a R:ℕ} (r:RetainedRecord p h a R) (g n:ℕ) (x:Fin k→ℝ) : ℝ :=
  let δ := r.val.deficit h a
  ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
    (∑j∈range (R-δ+1),localShiftedCoefficient G n (r.val.shift h) δ (n-r.val.outside a)
      r.val.star.val.card (blockLengths r.val.star x) j/(g:ℝ)^j)

/-- These coefficients are finite actual-record sums, independent of g. -/
def retainedKernelCoefficient {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} (p:CarrierPattern k) (n h a R j:ℕ) (x:Fin k→ℝ) : ℝ :=
  ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
    p.jacobian x*recordPrefactor G r.val n x*
      (if r.val.val.deficit h a ≤ j then ((8*Real.pi^2)^(r.val.val.deficit h a))⁻¹*
        localShiftedCoefficient G n (r.val.val.shift h) (r.val.val.deficit h a) (n-r.val.val.outside a)
          r.val.val.star.val.card (blockLengths r.val.val.star x) (j-r.val.val.deficit h a) else 0)

def retainedApproxKernel {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} (p:CarrierPattern k) (g n h a R:ℕ) (x:Fin k→ℝ) : ℝ :=
  ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
    p.jacobian x*recordPrefactor G r.val n x*recordPrefix G r.val g n x

/-- The reconstructed finite prefix has actual genus-independent coefficients.
This is exact finite algebra, independent of every asymptotic/tail estimate. -/
theorem retained_approx_expansion {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} (p:CarrierPattern k) (g n h a R:ℕ) (hst:3 ≤ 2*h+a+k) (x:Fin k→ℝ) :
    retainedApproxKernel G p g n h a R x =
      ∑j∈Icc 1 R,retainedKernelCoefficient G p n h a R j x/(g:ℝ)^j := by
  classical
  exact weighted_prefix_sum R (fun r:{r:RetainedRecord p h a R // r.val.outside a ≤ n}=>r.val.val.deficit h a)
    (fun r=>record_deficit_pos r.val hst) (fun r=>r.val.property.2.2.2)
    (fun r=>(8*Real.pi^2)^(r.val.val.deficit h a))
    (fun r=>p.jacobian x*recordPrefactor G r.val n x) (g:ℝ)
    (fun r j=>localShiftedCoefficient G n (r.val.val.shift h) (r.val.val.deficit h a)
      (n-r.val.val.outside a) r.val.val.star.val.card (blockLengths r.val.val.star x) j)

/-- Actual finite kernel remainder identity, after genuine record reconstruction. -/
theorem actual_kernel_remainder_identity {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} (p:CarrierPattern k) (g n h a R C:ℕ) (T:ℝ) (hC:8 ≤ C)
    (hdom:((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g)
    (hst:3 ≤ 2*h+a+k) (hN:2*R<ambientFactorialIndex g n) (x:Fin k→ℝ) :
    actualCarrierKernel G p g n h a x-retainedApproxKernel G p g n h a R x =
      patternBoundaryTail G p g n h a R x+
        ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
          p.jacobian x*recordPrefactor G r.val n x*recordRatioError G r.val g n x := by
  classical
  rw [actual_carrier_kernel_on_unabsorbed_domain G p g n h a R C T hC hdom hst hN x]
  unfold retainedApproxKernel
  have he : (∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
      p.jacobian x*recordPrefactor G r.val n x*recordRatioError G r.val g n x) =
      (∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
        p.jacobian x*recordPrefactor G r.val n x*(largeVolume G r.val g n x/cuspVolume G g n))-
      ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
        p.jacobian x*recordPrefactor G r.val n x*recordPrefix G r.val g n x := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    unfold recordRatioError recordPrefix
    ring
  rw [he]
  ring

lemma actual_pattern_boundary_tail_nonneg {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} (p:CarrierPattern k) (g n h a R:ℕ) (x:Fin k→ℝ) (hx:∀i,0 ≤ x i) :
    0 ≤ patternBoundaryTail G p g n h a R x := by
  unfold patternBoundaryTail
  apply sum_nonneg
  intro q hq
  split_ifs
  · apply mul_nonneg (p.jacobian_nonneg x hx)
    unfold labeledBoundaryWeight cuspVolume wpVolume
    positivity
  · exact le_rfl

/-- Absolute kernel error with the positive tail left unestimated. Every term
on the retained side is a literal actual record error, not a supplied bound. -/
theorem actual_kernel_abs_error {P:PsiTheory} (G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ} (p:CarrierPattern k) (g n h a R C:ℕ) (T:ℝ) (hC:8 ≤ C)
    (hdom:((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g)
    (hst:3 ≤ 2*h+a+k) (hN:2*R<ambientFactorialIndex g n) (x:Fin k→ℝ) (hx:∀i,0 ≤ x i) :
    |actualCarrierKernel G p g n h a x-∑j∈Icc 1 R,retainedKernelCoefficient G p n h a R j x/(g:ℝ)^j| ≤
      patternBoundaryTail G p g n h a R x+
        ∑r:{r:RetainedRecord p h a R // r.val.outside a ≤ n},
          |p.jacobian x*recordPrefactor G r.val n x*recordRatioError G r.val g n x| := by
  rw [←retained_approx_expansion G p g n h a R hst x,
    actual_kernel_remainder_identity G p g n h a R C T hC hdom hst hN x]
  exact (abs_add_le _ _).trans (add_le_add
    (le_of_eq (abs_of_nonneg (actual_pattern_boundary_tail_nonneg G p g n h a R x hx)))
    (abs_sum_le_sum_abs _ _))

end WP.V5.Spectral.RetainedProof
