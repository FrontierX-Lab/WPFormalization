import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftAtlasUnique.Pairs

/-! A finite value of the ORIGINAL raw-chain infimum supplies a finite-cost
chain. No compactness, metric completion or chosen graph path is assumed. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.GraftAtlasUnique
open MeasureTheory Set Common VertexRoot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry GraftRealizationProposal

theorem exists_finite_raw_chain {g : GraftedData} (H : GraftMetricRegularity g)
    (x y : GraftRawPoint g) :
    ∃ (n : ℕ) (p : Fin (n+1) → GraftRawPoint g),
      p 0=x ∧ p ⟨n,by omega⟩=y ∧
      ∀i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ) ≠ ⊤ := by
  classical
  have hlt : graftedChainEDistance g x y < ⊤ := lt_top_iff_ne_top.mpr (H.finite x y)
  simp only [graftedChainEDistance,iInf_lt_iff] at hlt
  obtain ⟨n,p,hlt⟩ := hlt
  by_cases hp : p 0=x ∧ p ⟨n,by omega⟩=y
  · have hsum : (∑i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ)) < ⊤ := by
      simpa only [ite_eq_left hp] using hlt
    refine ⟨n,p,hp.1,hp.2,?_⟩
    intro i
    exact ne_of_lt ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans_lt hsum)
  · simp only [ite_eq_right hp,lt_self_iff_false] at hlt

theorem charts_equal_along_finite_chain {g : GraftedData} (D E : GraftDevelopingAtlas g)
    (n : ℕ) (p : Fin (n+1) → GraftRawPoint g)
    (hf : ∀i : Fin n,graftedLinkCost g (p i.castSucc) (p i.succ) ≠ ⊤)
    (h0 : D.chart (p 0).1=E.chart (p 0).1) :
    ∀i,D.chart (p i).1=E.chart (p i).1 := by
  intro i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih => exact chart_equal_of_finite_link D E _ _ (hf i) ih

end WP.V5.Brownian.BC.GraftAtlasUnique
