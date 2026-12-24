import Papers.WP.Proof.Local.TwoCarrierHistogram.Admissible
import Papers.WP.Proof.Local.FullTwoCarrierMatching.Histograms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairHistogram
open WP.V5.GenuineChildCut
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.FullJointMatching

/-- The two ORDERED root factorials and every exterior factorial occur
once in the exact original labelled-cusp multinomial. -/
theorem two_root_factorial_product {k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ):
    ((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
      (∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞))=
      ∏v:Fin (Fintype.card (Vertex p)+1),((a v).factorial:ℝ≥0∞):=by
  have h01:selectedRoots p 0≠selectedRoots p 1:=fun h=>
    (by decide:(0:Fin 2)≠1) ((selectedRoots_injective p) h)
  have h1:selectedRoots p 1∈(Finset.univ.erase (selectedRoots p 0)):=
    Finset.mem_erase.mpr ⟨h01.symm,Finset.mem_univ _⟩
  rw [mul_assoc,Finset.mul_prod_erase _ (fun v=>((a v).factorial:ℝ≥0∞)) h1,
    Finset.mul_prod_erase _ (fun v=>((a v).factorial:ℝ≥0∞)) (Finset.mem_univ (selectedRoots p 0))]

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k1 k2:ℕ}(g M:ℕ)(p:SlotPattern (k1+k2))(e:Fin r≃Fin (Fintype.card p.Edge))
 (h:Fin (Fintype.card (Vertex p)+1)→ℕ)(x:PositiveLengths r)
 (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
 (f:BorelWindowTest R j)(q:BorelWindowTest S k)

/-- Exact literal n!/(a1!a2!prod exterior a_v!) for the ACTUAL independent
admissible two-root kernel. No cusp maps, empty fibres or stable genera
are dropped; root caps and Euler constraints remain inside the kernel. -/
theorem admissible_cusp_multinomial:
    (∑cs:Fin n→Fin (Fintype.card (Vertex p)+1),
      admissiblePositiveKernel F g M p (h,cs) e x R S hR hS j k hj hk f q)=
    ∑a∈Finset.finsuppAntidiag (Finset.univ:Finset (Fin (Fintype.card (Vertex p)+1))) n,
      ((n.factorial:ℝ≥0∞)/
        (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
          ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*
        histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q:=by
  simp_rw [admissible_kernel_eq_histogram]
  have hh:=complete_cusp_histogram_NN n (Fintype.card (Vertex p)+1)
    (fun a=>histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q)
  simpa only [two_root_factorial_product] using hh

/-- Exact fixed-histogram fibre version, retaining the entire root/exterior
cusp allocation rather than replacing it by a total-cusp bound. -/
theorem fixed_histogram_kernel_sum
    (a:Fin (Fintype.card (Vertex p)+1)→₀ℕ)(ha:a.sum (fun _ m=>m)=n):
    (∑cs:{s:Fin n→Fin (Fintype.card (Vertex p)+1)//cutCuspHistogram s=a},
      admissiblePositiveKernel F g M p (h,cs.val) e x R S hR hS j k hj hk f q)=
    ((n.factorial:ℝ≥0∞)/
      (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
        ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))*
      histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q:=by
  have hkern (cs:{s:Fin n→Fin (Fintype.card (Vertex p)+1)//cutCuspHistogram s=a}):
      admissiblePositiveKernel F g M p (h,cs.val) e x R S hR hS j k hj hk f q=
        histogramAdmissiblePositiveKernel F g M p e h a x R S hR hS j k hj hk f q:=by
    rw [admissible_kernel_eq_histogram,cs.property]
  have hd:0<(∏v:Fin (Fintype.card (Vertex p)+1),((a v).factorial:ℝ)):=by positivity
  have hc:=congrArg ENNReal.ofReal
    (cutCuspLabels_card_real n (Fintype.card (Vertex p)+1) a ha)
  rw [ENNReal.ofReal_div_of_pos hd,ENNReal.ofReal_prod_of_nonneg (fun _ _=>Nat.cast_nonneg _)] at hc
  simp only [ENNReal.ofReal_natCast] at hc
  simp only [hkern,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_subtype]
  rw [hc,two_root_factorial_product]

end WP.V5.Stage1.PairHistogram
