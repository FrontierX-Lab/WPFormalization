import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequenceExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.UniformCuspidalExclusion
open Set Filter
open scoped _root_.Topology ENNReal
open WP.V5.Stage1.GenusReindex

lemma positive_critical_background (c:ℝ)(hc:0≤c) :
    Tendsto (fun g:ℕ=>((⌊c*Real.sqrt (g:ℝ)⌋₊+1:ℕ):ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c):=by
  have hi:Tendsto (fun g:ℕ=>(1:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 0):=by
    simpa only [one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using
    (floor_sqrt_critical_ratio c hc).add hi

/-- A positive integer background permits the actual positive-cusp endpoint
argument even at density zero. This works for an arbitrary topological target;
no uniform bound or statistical conclusion is a premise. -/
lemma positive_genus_reindex {E:Type*}[TopologicalSpace E]
    (F:ℕ→ℕ→E)(L:E)(c:ℝ)(hc:0≤c)
    (hAll:∀(m:ℕ→ℕ),(∀g:ℕ,(1:ℕ)≤ m g)→
      Tendsto (fun g:ℕ=>(m g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c)→
      Tendsto (fun g=>F g (m g)) atTop (𝓝 L))
    (gs ns:ℕ→ℕ)(hgs:Tendsto gs atTop atTop)(hpos:∀i,1≤ns i)
    (hns:Tendsto (fun i=>(ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i=>F (gs i) (ns i)) atTop (𝓝 L):=by
  classical
  by_contra hbad
  rw [Filter.tendsto_def] at hbad
  push Not at hbad
  obtain ⟨U,hU,hfail⟩:=hbad
  have hf:∃ᶠi in atTop,F (gs i) (ns i)∉U:=by
    exact not_eventually.mp hfail
  obtain ⟨u,hu,hh⟩:=extraction_of_frequently_atTop hf
  obtain ⟨v,hv,hgv⟩:=strictMono_subseq_of_tendsto_atTop (hgs.comp hu.tendsto_atTop)
  let eta:ℕ→ℕ:=u∘v
  have heta:StrictMono eta:=hu.comp hv
  have hg:StrictMono (gs∘eta):=hgv
  let base:ℕ→ℕ:=fun g=>⌊c*Real.sqrt (g:ℝ)⌋₊+1
  let m:ℕ→ℕ:=Function.extend (gs∘eta) (ns∘eta) base
  have hratio:Tendsto (fun g:ℕ=>(m g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c):=
    strictMono_extend_limit (gs∘eta) (ns∘eta) base hg
      (fun g n=>(n:ℝ)/Real.sqrt (g:ℝ)) c (hns.comp heta.tendsto_atTop)
      (positive_critical_background c hc)
  have hmpos:∀g,1≤ m g:=by
    intro g
    by_cases h:∃i,(gs∘eta) i=g
    · obtain ⟨i,rfl⟩:=h
      rw [show m=Function.extend (gs∘eta) (ns∘eta) base from rfl,
        hg.injective.extend_apply (ns∘eta) base i]
      exact hpos (eta i)
    · rw [show m=Function.extend (gs∘eta) (ns∘eta) base from rfl,
        Function.extend_apply' (ns∘eta) base g h]
      exact Nat.succ_le_succ (Nat.zero_le _)
  have hF:=(hAll m hmpos hratio).comp hg.tendsto_atTop
  have hsub:Tendsto (fun j=>F (gs (eta j)) (ns (eta j))) atTop (𝓝 L):=by
    apply hF.congr'
    exact Eventually.of_forall (fun j=>
      congrArg (F (gs (eta j))) (hg.injective.extend_apply (ns∘eta) base j))
  obtain ⟨j,hj⟩:=(hsub.eventually hU).exists
  exact hh (v j) hj

/-- The original positive-cusp uniform envelope follows from convergent-ratio
sequences by compactness of [0,M], including the zero-density endpoint. -/
lemma uniform_positive_cusp_envelope (M:ℝ)(_hM:0<M)(F:ℕ→ℕ→ENNReal)
    (hseq:∀(gs ns:ℕ→ℕ),Tendsto gs atTop atTop→(∀i,1≤ns i)→
      ∀c:ℝ,c∈Icc (0:ℝ) M→
      Tendsto (fun i=>(ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)→
      Tendsto (fun i=>F (gs i) (ns i)) atTop (𝓝 0)) :
    Tendsto (fun g:ℕ=>⨆n:{n:ℕ//1≤n ∧ (n:ℝ)≤M*Real.sqrt (g:ℝ)},F g n.val)
      atTop (𝓝 0):=by
  classical
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_contra hbad
  have hf:∃ᶠg:ℕ in atTop,ε<⨆n:{n:ℕ//1≤n ∧ (n:ℝ)≤M*Real.sqrt (g:ℝ)},F g n.val:=by
    exact (not_eventually.mp hbad).mono (fun _ h=>lt_of_not_ge h)
  obtain ⟨gs,hgs,hfail⟩:=extraction_of_frequently_atTop hf
  have hex(i:ℕ):∃n:{n:ℕ//1≤n ∧ (n:ℝ)≤M*Real.sqrt (gs i:ℝ)},ε<F (gs i) n.val:=by
    simpa only [lt_iSup_iff] using hfail i
  let ns:ℕ→ℕ:=fun i=>(Classical.choose (hex i)).val
  have hpos(i:ℕ):1≤ns i:=(Classical.choose (hex i)).property.1
  have hbound(i:ℕ):(ns i:ℝ)≤M*Real.sqrt (gs i:ℝ):=(Classical.choose (hex i)).property.2
  have hratio(i:ℕ):(ns i:ℝ)/Real.sqrt (gs i:ℝ)∈Icc (0:ℝ) M:=by
    have hgpos:0<gs i:=by
      by_contra hg
      have hz:gs i=0:=by omega
      have h:=hbound i
      rw [hz] at h
      norm_num at h
      have hn:=hpos i
      omega
    have hs:0<Real.sqrt (gs i:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hgpos)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hs.le,(div_le_iff₀ hs).mpr (hbound i)⟩
  obtain ⟨c,hc,v,hv,hlim⟩:=isCompact_Icc.tendsto_subseq hratio
  have hL:=hseq (gs∘v) (ns∘v) (hgs.tendsto_atTop.comp hv.tendsto_atTop)
    (fun i=>hpos (v i)) c hc hlim
  obtain ⟨i,hi⟩:=(ENNReal.tendsto_nhds_zero.1 hL ε hε).exists
  exact (not_lt_of_ge hi) (Classical.choose_spec (hex (v i)))

end WP.V5.Stage1.UniformCuspidalExclusion
