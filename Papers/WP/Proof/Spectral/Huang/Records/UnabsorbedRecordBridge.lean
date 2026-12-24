import Papers.WP.Proof.Spectral.Huang.Records.RecordBudgets

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset

/-- Genuine finite retained-record identity on the source's WEAKER linear
unabsorbed domain. All actual volumes, labels, edge Jacobian and boundary tail
are unchanged. No local volume error, positive-tail or orbital bound is assumed. -/
theorem actual_carrier_kernel_on_unabsorbed_domain {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k : ℕ} (p : CarrierPattern k)
    (g n h a R C : ℕ) (T : ℝ) (hC : 8 ≤ C)
    (hdom : ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g)
    (hst : 3 ≤ 2*h+a+k) (hN : 2*R<ambientFactorialIndex g n) (x : Fin k→ℝ) :
    actualCarrierKernel G p g n h a x =
      (∑c:{c : RetainedRecord p h a R // c.val.outside a ≤ n},
        p.jacobian x*recordPrefactor G c.val n x*
          (largeVolume G c.val g n x/cuspVolume G g n))+
      patternBoundaryTail G p g n h a R x := by
  classical
  have hg := unabsorbed_reconstruction_genus C R n g T hC hdom
  rw [actual_carrier_kernel_retained G p g n h a R hst hg hN x]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [reconstructed_boundary_weight]
  ring

end WP.V5.Spectral.RetainedProof
