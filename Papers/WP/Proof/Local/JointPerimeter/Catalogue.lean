import Papers.WP.Proof.Local.WordClusters.CatalogClusters

/-! The actual joint B union B² catalogue of the SAME physical source.
Every nonannular cluster is a subset of that ONE catalogue; no unrelated
individual short-curve supports, connectivity or carrier budget is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
universe u v
namespace WP.V5.JointPerimeter
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W)

lemma clusterCurves_subset_closedWordCatalog (c : Cluster B hc h W D) :
    clusterCurves B hc h W D c⊆closedWordCatalog B.surface hc h B.curves W D := by
  intro delta hd
  obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hd
  exact ((catalog B hc h W D).equivFin.symm i).property

lemma cluster_length_le_catalogue (c : Cluster B hc h W D) :
    (∑ delta∈clusterCurves B hc h W D c,B.curves.length delta)≤
      ∑ delta∈closedWordCatalog B.surface hc h B.curves W D,B.curves.length delta :=
  Finset.sum_le_sum_of_subset_of_nonneg (clusterCurves_subset_closedWordCatalog B hc h W D c)
    (fun delta _hd _hn=>(B.curves.representative delta).period_pos.le)

/-- The SAME connected trace cluster of a true j-tuple's B union B² has
physical graph length at most Lambda0 = 2R(2j+(2j)^2). It includes all true
word products and deduplicates the actual primitive classes only once. -/
theorem tuple_cluster_length_le {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (R : ℝ) (hR : 0≤R) (ha : ∀ i,displacement (a i)≤R)
    (c : Cluster B hc h (shortBasedWords a) D) :
    (∑ delta∈clusterCurves B hc h (shortBasedWords a) D c,B.curves.length delta)≤
      2*R*(2*(j : ℝ)+(2*(j : ℝ))^2) :=
  (cluster_length_le_catalogue B hc h (shortBasedWords a) D c).trans
    (closedBasedWordCatalog_length_le B.surface hc h B.curves a D R hR ha)

/-- The source word budget at an ARBITRARY actual basepoint. This is
needed for original deck tuples read from a nonidentity frame. -/
theorem shortBasedWords_total_length_at_le {j : ℕ} (a : Fin j→PSL2)
    (z : ℍ) (R : ℝ) (hR : 0≤R) (ha : ∀ i,dist z (a i • z)≤R) :
    (∑ b∈shortBasedWords a,dist z (b • z))≤2*R*(2*(j : ℝ)+(2*(j : ℝ))^2) := by
  have hletter (b : PSL2) (hb : b∈basedLetters a) : dist z (b • z)≤R := by
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
      exact ha i
    · obtain ⟨i,_hi,rfl⟩:=Finset.mem_image.mp hb
      rw [WP.V5.RootedHolonomy.displacement_inv]
      exact ha i
  have hword (b : PSL2) (hb : b∈shortBasedWords a) : dist z (b • z)≤2*R := by
    rcases Finset.mem_union.mp hb with hb | hb
    · exact (hletter b hb).trans (by linarith)
    · obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_mul.mp hb
      rw [mul_smul]
      have hm : dist z (u • (v • z))≤dist z (u • z)+dist z (v • z) := by
        calc
          _ ≤ dist z (u • z)+dist (u • z) (u • (v • z)):=dist_triangle _ _ _
          _ = _ := by rw [(isometry_smul ℍ u).dist_eq]
      exact hm.trans (by linarith [hletter u hu,hletter v hv])
  have hcard : ((shortBasedWords a).card : ℝ)≤2*(j : ℝ)+(2*(j : ℝ))^2 := by
    exact_mod_cast shortBasedWords_card_le a
  calc
    _ ≤ ∑ _b∈shortBasedWords a,2*R:=Finset.sum_le_sum (fun b hb=>hword b hb)
    _ = 2*R*((shortBasedWords a).card : ℝ):=by simp [mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left hcard (by positivity)

theorem tuple_cluster_length_at_le {j : ℕ} (a : Fin j→PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (z : ℍ) (R : ℝ) (hR : 0≤R) (ha : ∀ i,dist z (a i • z)≤R)
    (c : Cluster B hc h (shortBasedWords a) D) :
    (∑ delta∈clusterCurves B hc h (shortBasedWords a) D c,B.curves.length delta)≤
      2*R*(2*(j : ℝ)+(2*(j : ℝ))^2) :=
  (cluster_length_le_catalogue B hc h (shortBasedWords a) D c).trans
    ((closedWordCatalog_total_length_le B.surface hc h B.curves _ D z).trans
      (shortBasedWords_total_length_at_le a z R hR ha))

end WP.V5.JointPerimeter
