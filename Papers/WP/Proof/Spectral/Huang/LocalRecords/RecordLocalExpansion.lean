import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolume

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Real Finset

lemma local_threshold_domination (c C R H₀ δ : ℕ) (T : ℝ)
    (hC : 8 ≤ C) (hcC : 2*c ≤ C) (hc : 1 ≤ c) (hδ : δ ≤ R) (hH : H₀ ≤ R+1) :
    (((c*(R-δ+H₀+δ+1):ℕ):ℝ)^c) ≤ (((C*huangOrder R T:ℕ):ℝ)^C) := by
  have ho : R+1 ≤ huangOrder R T := by unfold huangOrder;omega
  have hL : R-δ+H₀+δ+1 ≤ 2*huangOrder R T := by omega
  have hbaseN : c*(R-δ+H₀+δ+1) ≤ C*huangOrder R T := by nlinarith
  have hbase : ((c*(R-δ+H₀+δ+1):ℕ):ℝ) ≤ ((C*huangOrder R T:ℕ):ℝ) := by exact_mod_cast hbaseN
  have hbig : (1:ℝ) ≤ ((C*huangOrder R T:ℕ):ℝ) := by
    have hnat : 1 ≤ C*huangOrder R T := by nlinarith
    exact_mod_cast hnat
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase c).trans
    (pow_le_pow_right₀ hbig (by omega))

/-- Local4.2 instantiated at each genuine reconstructed giant. The universal
support/order threshold is still linear in n+1; no positive-tail or record-sum
estimate has become a premise. The local coefficient objects are actual limits. -/
theorem record_local_expansion {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ c C : ℕ,2 ≤ c ∧ 8 ≤ C ∧ ∀{k:ℕ}(p:CarrierPattern k)(h a R n g:ℕ)(T:ℝ)
      (r:RetainedRecord p h a R),3 ≤ 2*h+a+k → r.val.outside a ≤ n →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      let δ := r.val.deficit h a
      let H₀ := r.val.shift h
      let X := ∑i,blockLengths r.val.star x i
      let L := R-δ+H₀+δ+1
      |largeVolume G r g n x/cuspVolume G g n-
        ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
          (∑j∈range (R-δ+1),localShiftedCoefficient G n H₀ δ (n-r.val.outside a)
            r.val.star.val.card (blockLengths r.val.star x) j/(g:ℝ)^j)| ≤
        (1/(g:ℝ)^(R+1))*(n+1:ℝ)^(R-δ+1)*
          (((c*L:ℕ):ℝ)^(c*(R-δ+1)))*(1+X)^(2*(R-δ)+2)*exp (X/2) := by
  obtain ⟨c,hc,hclass⟩ := local_shifted_volume_classical G
  let C := max 8 (2*c)
  have hC : 8 ≤ C := le_max_left _ _
  have hcC : 2*c ≤ C := le_max_right _ _
  refine ⟨c,C,hc,hC,?_⟩
  intro k p h a R n g T r hst hn hdom x hx
  let δ := r.val.deficit h a
  let H₀ := r.val.shift h
  have hδ : 1 ≤ δ := record_deficit_pos r hst
  have hδR : δ ≤ R := r.property.2.2.2
  have hH : H₀ ≤ R+1 := record_shift_le_order r hst
  have hmarked := record_marked_count r hst n hn
  have heq : n-r.val.outside a+r.val.star.val.card+δ=n+2*H₀ := by
    have he := record_shift_outside_identity r hst
    dsimp [δ,H₀]
    omega
  have hx' : ∀i,0 ≤ blockLengths r.val.star x i := fun i => hx _
  have hh := hclass (R-δ) H₀ δ n (n-r.val.outside a) r.val.star.val.card
    (blockLengths r.val.star x) hδ hmarked.2 heq hx'
  have hthreshold := local_threshold_domination c C R H₀ δ T hC hcC (by omega) hδR hH
  have hlocal : (((c*(R-δ+H₀+δ+1):ℕ):ℝ)^c)*(n+1:ℝ) ≤ g :=
    (mul_le_mul_of_nonneg_right hthreshold (by positivity)).trans hdom
  have herr := hh.1 g hlocal
  dsimp [δ,H₀] at herr ⊢
  simpa only [localShiftedRatio,largeVolume,
    show r.val.deficit h a+(R-r.val.deficit h a)+1=R+1 by omega] using herr

end WP.V5.Spectral.RetainedProof
