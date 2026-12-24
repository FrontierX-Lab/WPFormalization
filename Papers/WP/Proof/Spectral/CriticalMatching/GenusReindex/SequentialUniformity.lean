import Papers.WP.Proof.Spectral.CriticalMatching.GenusReindex.SequenceExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.GenusReindex
open Set Filter
open scoped _root_.Topology

/-- Every genuine critical diagonal n(g) controls arbitrary genus/cusp
sequences. The extension is constructed from a strict failure subsequence;
no uniform-threshold or desired convergence field is assumed. -/
theorem genus_sequences_of_all_diagonals
    (r:ℕ→ℕ→ℝ)(c:ℝ)(base:ℕ→ℕ)
    (hbase:Tendsto (fun g=>r g (base g)) atTop (𝓝 c))
    (F:ℕ→ℕ→ℝ)(L:ℝ)
    (hAll:∀m:ℕ→ℕ,Tendsto (fun g=>r g (m g)) atTop (𝓝 c)→
      Tendsto (fun g=>F g (m g)) atTop (𝓝 L))
    (gs ns:ℕ→ℕ)(hgs:Tendsto gs atTop atTop)
    (hns:Tendsto (fun i=>r (gs i) (ns i)) atTop (𝓝 c)) :
    Tendsto (fun i=>F (gs i) (ns i)) atTop (𝓝 L):=by
  classical
  by_contra hbad
  rw [Metric.tendsto_nhds] at hbad
  push Not at hbad
  obtain ⟨ε,hε,hfrequent⟩:=hbad
  obtain ⟨u,hu,hfail⟩:=extraction_of_frequently_atTop hfrequent
  obtain ⟨v,hv,hgv⟩:=strictMono_subseq_of_tendsto_atTop (hgs.comp hu.tendsto_atTop)
  let η:ℕ→ℕ:=u∘v
  have hη:StrictMono η:=hu.comp hv
  have hgη:StrictMono (gs∘η):=hgv
  let m:ℕ→ℕ:=Function.extend (gs∘η) (ns∘η) base
  have hr:Tendsto (fun g=>r g (m g)) atTop (𝓝 c):=
    strictMono_extend_limit (gs∘η) (ns∘η) base hgη r c (hns.comp hη.tendsto_atTop) hbase
  have hF:=hAll m hr
  have hsub:Tendsto (fun j=>F (gs (η j)) (ns (η j))) atTop (𝓝 L):=by
    have h:=hF.comp hgη.tendsto_atTop
    apply h.congr'
    exact Eventually.of_forall (fun j=>
      congrArg (F (gs (η j))) (hgη.injective.extend_apply (ns∘η) base j))
  obtain ⟨j,hj⟩:=((Metric.tendsto_nhds.mp hsub) ε hε).exists
  have hb:=hfail (v j)
  exact (not_lt_of_ge hb) hj

/-- Physical critical scaling with the exact n/sqrt(g) normalization. -/
theorem critical_genus_reindex (c:ℝ)(hc:0≤c)(F:ℕ→ℕ→ℝ)(L:ℝ)
    (hAll:∀m:ℕ→ℕ,
      Tendsto (fun g:ℕ=>(m g:ℝ)/Real.sqrt (g:ℝ)) atTop (𝓝 c)→
      Tendsto (fun g=>F g (m g)) atTop (𝓝 L))
    (gs ns:ℕ→ℕ)(hgs:Tendsto gs atTop atTop)
    (hns:Tendsto (fun i=>(ns i:ℝ)/Real.sqrt (gs i:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i=>F (gs i) (ns i)) atTop (𝓝 L):=
  genus_sequences_of_all_diagonals (fun g n=>(n:ℝ)/Real.sqrt (g:ℝ)) c
    (fun g=>⌊c*Real.sqrt (g:ℝ)⌋₊) (floor_sqrt_critical_ratio c hc) F L hAll gs ns hgs hns

end WP.V5.Stage1.GenusReindex
