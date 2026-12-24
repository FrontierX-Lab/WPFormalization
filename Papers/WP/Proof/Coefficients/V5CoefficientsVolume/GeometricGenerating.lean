import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeDefinitions
import Papers.WP.Proof.Volumes.BoundaryCoefficientIdentification
import Papers.WP.Proof.Volumes.BoundaryCenteredGenerating
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma extended_lengths_append (p k : ℕ) (L : Fin p → ℝ) :
    extendBoundaryLengths (p+k) L=Fin.append L (fun _ : Fin k => 0) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [extendBoundaryLengths]
  · simp [extendBoundaryLengths,show ¬p+j.val<p by omega]

lemma extended_lengths_nonnegative (p n : ℕ) (L : Fin p → ℝ) (hL : ∀ i,0≤L i) :
    ∀ i,0≤extendBoundaryLengths n L i := by
  intro i
  unfold extendBoundaryLengths
  split_ifs
  · exact hL _
  · exact le_rfl

lemma geometric_boundary_coefficient (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hg : 2≤g) (hp : 1≤p) (L : Fin p → ℝ) (hL : ∀ i,0≤L i) (k : ℕ) :
    (wpVolume G g (p+k) (extendBoundaryLengths (p+k) L) : ℂ)/
      ((2*(Real.pi : ℂ)^2)^(dimension g (p+k))*(k.factorial : ℂ))=
      WP.coeff (boundaryG P g p L) k := by
  have hs : Stable g (p+k) := by unfold Stable; omega
  have hv : wpVolume G g (p+k) (extendBoundaryLengths (p+k) L)=
      boundaryVolumeModel P g (k+p) (Fin.append (fun _ : Fin k => 0) L) := by
    rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g (p+k) _ hs (extended_lengths_nonnegative p (p+k) L hL),
      extended_lengths_append]
    exact (boundaryVolumeModel_zero_prefix_eq_suffix P g k p L).symm
  rw [hv,boundaryG_coefficient P g p hg hp L k]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Nat.add_comm p k]

lemma geometric_boundary_hasSum_model (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hg : 2≤g) (hp : 1≤p) (L : Fin p → ℝ) (hL : ∀ i,0≤L i)
    (z : ℂ) (hz : ‖z‖<xCritical) :
    HasSum (fun k : ℕ => (wpVolume G g (p+k) (extendBoundaryLengths (p+k) L) : ℂ)*z^k/
      ((2*(Real.pi : ℂ)^2)^(dimension g (p+k))*(k.factorial : ℂ))) (boundaryG P g p L z) := by
  convert boundaryG_taylor P g p L z hz using 1
  funext k
  rw [←geometric_boundary_coefficient P G g p hg hp L hL k]
  ring

lemma geometric_boundary_generating_eq (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (hg : 2≤g) (hp : 1≤p) (L : Fin p → ℝ) (hL : ∀ i,0≤L i)
    (z : ℂ) (hz : ‖z‖<xCritical) : geometricBoundaryGenerating P G g p L z=boundaryG P g p L z :=
  (geometric_boundary_hasSum_model P G g p hg hp L hL z hz).tsum_eq

theorem geometric_boundary_generating_converges_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (hL : ∀ i,0≤L i) (z : ℂ) (hz : ‖z‖<xCritical) :
    HasSum (fun k : ℕ =>
      (wpVolume G g (p+k) (extendBoundaryLengths (p+k) L) : ℂ)*z^k/
        ((2*(Real.pi : ℂ)^2)^(dimension g (p+k))*(k.factorial : ℂ)))
      (geometricBoundaryGenerating P G g p L z) := by
  rw [geometric_boundary_generating_eq P G g p hg hp L hL z hz]
  exact geometric_boundary_hasSum_model P G g p hg hp L hL z hz

end WP.V5.CoefficientsVolume
