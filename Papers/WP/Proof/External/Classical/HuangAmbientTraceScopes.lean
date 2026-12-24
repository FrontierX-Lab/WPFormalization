import Papers.WP.Proof.Spectral.Huang.AmbientSource.SmoothExceptionalDiagonal
import Papers.WP.Proof.Spectral.Huang.AmbientSource.SmoothCompressionNorm
import Papers.WP.Proof.Spectral.Huang.AmbientSource.Targets
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.NormalizedRetainedMassClassical

/-! The original pointwise geometric trace, ambient retained mass, and
the separately registered ordinary spectral compression. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientSpectral.Classical
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open MeasureTheory

set_option warningAsError false in
theorem exact_removed_trace {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H)
    {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B) :
    exactRemovedTraceTarget G H A B W := by
  intro b L K hL hK hTests g n Q hs _ _ p hDeg X
  unfold actualRemovedTrace actualTrace
  rw [actual_original_geometric_trace A B W g n hs X b L K
    (zero_le_one.trans hL) hK hTests Q p hDeg]

set_option warningAsError false in
theorem smooth_compression {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H)
    {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B) :
    smoothCompressionTarget G H A B W := by
  intro S R b L K hL hK hTests ξ hξ g n Q hs hn hQ X
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hn₀ : 1 ≤ n := (by decide : 1 ≤ 3).trans hn
  have hY := WP.V5.Spectral.DetectorProof.truncationHeight_ge_one L Q hL₀
  obtain ⟨_, basis, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (A.model g n X).surface.area)
  have hDiag := WP.V5.Spectral.CriticalMeanProof.actual_huang_ambient_smooth_removed_diagonal
    A B W S R g n hs X hn₀ b ξ hξ L Q hY basis
  exact actual_huang_smooth_compression_norm A B W g n hs X hn₀ b ξ hξ.1.continuous L hL₀ Q
    _ basis hDiag

set_option warningAsError false in
theorem normalized_retained_tail {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H)
    {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B) :
    normalizedRetainedTailTarget G H A B W :=
  WP.V5.Spectral.RetainedMassSource.ambient_normalized_eigenfunction_retained_tail A B W

end WP.V5.AmbientSpectral.Classical
