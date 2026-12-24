import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.Volumes.BoundaryProof

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma extended_boundary_factor_product (p n : ℕ) (hpn : p≤n) (L : Fin p → ℝ) (Y : ℝ) :
    (∏ i : Fin n, boundaryFactor Y (extendBoundaryLengths n L i))=∏ i, boundaryFactor Y (L i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hpn
  rw [extended_lengths_append,Fin.prod_univ_add]
  simp [boundaryFactor_zero_length]

theorem geometric_bounded_boundaries_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ℕ) (hp : 1≤p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∀ ε : ℝ, 0<ε → ∃ g₀ : ℕ, 2≤g₀ ∧ ∀ g : ℕ, g₀≤g →
      ∀ n : ℕ, p≤n → ∀ L : Fin p → ℝ, (∀ i, L i∈Icc 0 L₀) →
        |wpVolume G g n (extendBoundaryLengths n L) /
            (cuspVolume G g n * ∏ i, boundaryFactor (densityY ((n : ℝ)/g)) (L i))-1| ≤ ε := by
  intro ε hε
  obtain ⟨g₀,hg₀⟩ := bounded_boundaries_proof P p hp L₀ hL₀ ε hε
  refine ⟨max g₀ 2,le_max_right _ _,?_⟩
  intro g hg n hn L hL
  have hgs : 2≤g := (le_max_right _ _).trans hg
  have hs : Stable g n := by unfold Stable;omega
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g n _ hs
      (extended_lengths_nonnegative p n L (fun i => (hL i).1)),
    Geometry.cuspVolume_eq_volumeModel P G g n hs]
  rw [←extended_boundary_factor_product p n hn L]
  apply hg₀ g ((le_max_left _ _).trans hg) n hn _
    (extended_lengths_nonnegative p n L (fun i => (hL i).1))
  · intro i
    unfold extendBoundaryLengths
    split_ifs
    · exact (hL _).2
    · exact hL₀
  · intro i hi
    simp [extendBoundaryLengths,show ¬i.val<p by omega]

end WP.V5.CoefficientsVolume
