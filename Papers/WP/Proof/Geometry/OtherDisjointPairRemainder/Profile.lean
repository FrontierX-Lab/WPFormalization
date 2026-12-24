import Papers.WP.Proof.Critical.CutCanonicalPartition
import Papers.WP.Proof.Critical.CutPartitionOrbitSummation
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity
import Papers.WP.Proof.Coefficients.V5ClassifiedCoefficient.FixedProfile

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators
namespace WP.V5.Stage1.OtherDisjointPairs
open Set WP.External WP.Critical WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.ActualBoundaryGraph

variable {n u v w : ℕ} (D : MulticurveCutData n 2)

lemma components_bounds (hc : D.ConnectedWithin Finset.univ) :
    1≤D.components ∧ D.components≤3 := by
  obtain ⟨c,_⟩ := hc.1
  exact ⟨by have h := c.isLt;omega,connected_components_le D hc⟩

/-- Exact original two-edge Euler loss. This is a pure scalar instance of
the proved general bound, NOT a constructed annular-carrier realization. -/
lemma two_edge_deficit (Q : ℕ) : fixedGraphGenusDeficit 0 4 0 Q 2=3-Q := by
  unfold fixedGraphGenusDeficit
  omega

lemma two_edge_genus_sum {g : ℕ} (hg : 3≤g) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑c,D.genus c)+2+1=g+D.components) :
    (∑c,D.genus c)=g-(3-D.components) := by
  have hQ := components_bounds D hc
  omega

lemma partition_genus_recover (R : CutVertexPartition D.components u v w)
    (hf : CutDataFitsPartition D R) :
    R.genusVector (fun i => D.genus (R.stableVertex i))=D.genus :=
  R.genusVector_eq_of_leaf_zero D.genus (fun i => (hf.1 i).1) (fun i => (hf.2.1 i).1)

/-- w is POSITIVE by actual Euler and g>2. No stable exterior vertex is
assumed merely to invoke the genus-sum bound. -/
lemma stable_count_positive {g : ℕ} (hg : 3≤g) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑c,D.genus c)+2+1=g+D.components)
    (R : CutVertexPartition D.components u v w) (hf : CutDataFitsPartition D R) : 1≤w := by
  by_contra hn
  have hw : w=0 := by omega
  subst w
  have hs := R.genus_sum (fun i => D.genus (R.stableVertex i))
  rw [partition_genus_recover D R hf] at hs
  simp only [Finset.univ_eq_empty,Finset.sum_empty] at hs
  have hQ := components_bounds D hc
  omega

lemma partition_slots (R : CutVertexPartition D.components u v w)
    (hf : CutDataFitsPartition D R) :
    (∑i, CutGraphData.degree D (R.stableVertex i))+u+2*v=4 := by
  have h := R.degrees_sum (CutGraphData.degree D) (fun i => (hf.1 i).2) (fun i => (hf.2.1 i).2)
  have hd := CutGraphData.sum_degree D
  omega

lemma stable_genus_sum {g : ℕ} (hg : 3≤g) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑c,D.genus c)+2+1=g+D.components)
    (R : CutVertexPartition D.components u v w) (hf : CutDataFitsPartition D R) :
    (∑i,D.genus (R.stableVertex i))=g-fixedGraphGenusDeficit 0 4 0 (u+v+w) 2 := by
  have hs := R.genus_sum (fun i => D.genus (R.stableVertex i))
  rw [partition_genus_recover D R hf] at hs
  rw [two_edge_deficit,←R.components_eq,←hs]
  exact two_edge_genus_sum D hg hc he

/-- Any positive source exponent above1 forces precisely two planar
one-boundary caps and a single stable root. The actual star recognition
is a separate next lemma, rather than a profile-label convention. -/
lemma only_superlinear_profile {g : ℕ} (hg : 3≤g) (hc : D.ConnectedWithin Finset.univ)
    (he : (∑c,D.genus c)+2+1=g+D.components)
    (R : CutVertexPartition D.components u v w) (hf : CutDataFitsPartition D R) (hu : w<u) :
    D.components=3 ∧ u=2 ∧ v=0 ∧ w=1 ∧
      (∑i,CutGraphData.degree D (R.stableVertex i))=2 := by
  have hQ := components_bounds D hc
  have hR := R.components_eq
  have hw := stable_count_positive D hg hc he R hf
  have hp := partition_slots D R hf
  omega

lemma two_edge_pattern (u v w g : ℕ) (x : ℝ) :
    patternScale 0 4 0 u v w 2 g x=
      Z (inverseY x)^((1 : ℤ)-u)*
        Real.rpow (r (inverseY x)) ((3-(u : ℝ)-2*(v : ℝ))/2)*
          (g : ℝ)^((u : ℤ)-w) := by
  unfold patternScale
  congr 2 <;> congr 1 <;> ring

lemma subleading_genus_power (u w g : ℕ) (hu : u≤w) (hg : 1≤g) :
    (g : ℝ)^((u : ℤ)-w)≤1 :=
  zpow_le_one_of_nonpos₀ (by exact_mod_cast hg) (by omega)

end WP.V5.Stage1.OtherDisjointPairs
