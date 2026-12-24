import Papers.WP.Proof.Spectral.Huang.Envelope.AllGenusEnvelope
import Papers.WP.Proof.Spectral.Huang.RawUpper.VolumeEnvelopeUpper

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.EnvelopeProof
open WP WP.External Real

/-- All three inequalities in v5 Lemma J.3, on the same supplied WP geometry.
The stable upper envelope includes terminal types; the lower bound includes
every g>=2 and every n>=0; the boundary bound includes the empty vector. -/
theorem huang_volume_envelope_complete (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ U b k : ℝ, 1 ≤ U ∧ 0 < b ∧ 0 < k ∧
      (∀ u v : ℕ, Stable u v →
        cuspVolume G u v ≤ U * (4*Real.pi^2)^(2*u+v-3) * ((2*u+v-3).factorial : ℝ) /
          sqrt (complexity u v)) ∧
      (∀ g : ℕ, 2 ≤ g → ∀ n : ℕ,
        b * (4*Real.pi^2)^(2*g+n-3) * ((2*g+n-3).factorial : ℝ) / sqrt (g : ℝ) *
          exp (-k * (n : ℝ) * ((n : ℝ) + 1) / (2*g)) ≤ cuspVolume G g n) ∧
      ∀ u v : ℕ, Stable u v → ∀ L : Fin v → ℝ, (∀ i, 0 ≤ L i) →
        wpVolume G u v L ≤ cuspVolume G u v * exp ((∑ i, L i) / 2) := by
  obtain ⟨U,hU,hupper⟩ := WP.V5.Spectral.RawUpper.cuspVolume_stable_upper P G
  obtain ⟨b,k,hb,hk,hlower⟩ := volumeModel_full_lower P
  refine ⟨U,b,k,hU,hb,hk,hupper,?_,?_⟩
  · intro g hg n
    rw [WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
    exact hlower g hg n
  · exact WP.V5.Spectral.RawUpper.wpVolume_stable_boundary_upper P G

/-- The g>=2,n=0 clause, for every finite genus as well as the asymptotic
range. This is a consequence of the complete proof, not an added input. -/
theorem closed_volume_uniform_lower (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ b : ℝ, 0 < b ∧ ∀ g : ℕ, 2 ≤ g →
      b * (4*Real.pi^2)^(2*g-3) * ((2*g-3).factorial : ℝ) / sqrt (g : ℝ) ≤
        cuspVolume G g 0 := by
  obtain ⟨_U,b,_k,_hU,hb,_hk,_hupper,hlower,_hboundary⟩ := huang_volume_envelope_complete P G
  refine ⟨b,hb,?_⟩
  intro g hg
  simpa only [Nat.add_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add, zero_div,
    exp_zero, mul_one] using hlower g hg 0

end WP.V5.Spectral.EnvelopeProof
