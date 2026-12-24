import Papers.WP.Proof.HigherOrder.V5SourceCertificateThreshold

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- A smaller positive exponential rate preserves the complete source
certificate, retaining its actual functions, finite J and cutoff. -/
lemma source_certificate_decrease_rate (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
    (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ)
    (anew : ℝ) (hcert : SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H)
    (hanew : 0 < anew) (ha : anew ≤ a) :
    SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
      Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 anew c cPhase Camp Cpo Bpo C H := by
  rcases hcert with ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,hG⟩
  refine ⟨h01,h02,h03,h04,h05,h06,h07,h08,h09,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,hanew,ha.trans h35,h36,h37,h38,h39,h40,h41,h42,?_⟩
  intro g hs hg
  let h : ℝ := complexity g p
  have hh : 0 < h := zero_lt_one.trans (h39.trans_le hg)
  have hexp : Real.exp (-a*h) ≤ Real.exp (-anew*h) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right ha hh.le])
  have hC : 0 ≤ C := zero_le_one.trans h38
  have hb (W : ℝ) (hW : 0 ≤ W) : C*W*Real.exp (-a*h) ≤ C*W*Real.exp (-anew*h) :=
    mul_le_mul_of_nonneg_left hexp (mul_nonneg hC hW)
  have hb1 : C*Real.exp (-a*h) ≤ C*Real.exp (-anew*h) := mul_le_mul_of_nonneg_left hexp hC
  have hQ (k : ℕ) : 0 ≤ extractionQ g p k :=
    (WP.Analysis.V5.actual_extractionQ_positive g p k hh).le
  rcases hG g hs hg with ⟨q01,q02,q03,q04,q05,q06,q07,q08,q09,q10,q11,q12,q13⟩
  refine ⟨q01,q02,q03,q04,q05,q06,q07,q08,q09,?_,?_,?_,?_⟩
  · intro z hz
    exact (q10 z hz).trans hb1
  · intro k hk
    exact (q11 k hk).trans (hb _ (hQ k))
  · intro k hk x hx hroot
    rcases q12 k hk x hx hroot with ⟨t01,t02,t03,t04,t05,t06⟩
    refine ⟨t01,t02,t03,t04,?_,t06⟩
    intro hlarge
    rcases t05 hlarge with ⟨l01,l02,l03,l04,l05,l06,l07⟩
    refine ⟨l01,l02,?_,l04.trans hb1,l05.trans hb1,l06,l07.trans (hb _ (hQ k))⟩
    intro t ht
    exact (l03 t ht).trans hb1
  · intro k hk
    exact (q13 k hk).trans (hb _ (hQ k))

end WP.HigherOrder.V5
