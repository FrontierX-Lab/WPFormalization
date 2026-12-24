import Papers.WP.Proof.Spectral.NormalWeakH1.WeakH1

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Actual coordinate domains in the existing real-product plane are open. -/
theorem coordinateDomain_open (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ) :
    IsOpen (coordinateDomain X G i) := by
  let := G.charts
  apply (G.atlas.chart i).open_target.preimage
  exact Complex.equivRealProdCLM.symm.continuous

/-- Compactness bounds the ORIGINAL first-chart selector. Thus its area/
gradient partition uses only finitely many original cells on this carrier,
without replacing the atlas or its measure by another one. -/
theorem first_chart_index_bounded (X : ProperPointedMeasured) [CompactSpace X]
    (G : ConformalRealization X) :
    letI := G.charts
    ∃ N : ℕ, ∀ p : X, chartIndex G.atlas p ≤ N := by
  classical
  let := G.charts
  obtain ⟨I,hI⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun i : ℕ => (G.atlas.chart i).source) (fun i => (G.atlas.chart i).open_source)
    (by intro p _;exact mem_iUnion.mpr (G.atlas.cover p))
  refine ⟨I.sup id,?_⟩
  intro p
  obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp (hI (mem_univ p))
  have hmin : chartIndex G.atlas p ≤ i := by
    change Nat.find (G.atlas.cover p) ≤ i
    exact Nat.find_le hp
  exact hmin.trans (Finset.le_sup (f:=id) hi)

end WP.V5.Spectral.NormalWeakH1
