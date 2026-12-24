import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Fibre
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.CapWeights
import Papers.WP.Proof.Spectral.Huang.RecordSource.FillingCutoffIndependence

/-! M-only identities for the ORIGINAL actual integrand. No Huang global
orbital formula, fibre-envelope field, integrability field, or source law is
an assumption of these identities. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
open scoped BigOperators
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RecordsProof Set MeasureTheory Filter
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)

/-- Restore the physical volume before transporting the actual finite
primitive/repetition cutoff identity. No positivity of that volume is needed. -/
theorem rawFibre_cutoff_mono (a k : ℕ) (hs : Stable 0 (a+k)) (L : Fin k→ℝ)
    (f : ℝ→ℝ) {T U : ℝ} (hTU : T≤U) (hf : ∀t,T < |t| → f t=0) :
    rawFibre M a k hs L f T=rawFibre M a k hs L f U := by
  rw [rawFibre_eq_volume_mul_average,rawFibre_eq_volume_mul_average,
    carrier_fibre_cutoff_mono G M 0 a k hs L f hTU hf]

theorem rawFibre_cutoff_independent (a k : ℕ) (hs : Stable 0 (a+k)) (L : Fin k→ℝ)
    (f : ℝ→ℝ) (T U : ℝ) (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    rawFibre M a k hs L f T=rawFibre M a k hs L f U :=
  (rawFibre_cutoff_mono M a k hs L f (le_max_left T U) hfT).trans
    (rawFibre_cutoff_mono M a k hs L f (le_max_right T U) hfU).symm

theorem normalizedFibre_cutoff_independent (a k : ℕ) (hs : Stable 0 (a+k)) (L : Fin k→ℝ)
    (f : ℝ→ℝ) (T U : ℝ) (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    normalizedFibre M a k hs L f T=normalizedFibre M a k hs L f U := by
  unfold normalizedFibre
  rw [rawFibre_cutoff_independent M a k hs L f T U hfT hfU]

/-- This is equality of the full physical length integrals, not merely of
normalized averages or of a formally chosen finite truncation. -/
theorem typeFunctional_cutoff_independent (a k : ℕ) (hs : Stable 0 (a+k))
    (lam : ℝ) (f : ℝ→ℝ) (T U : ℝ)
    (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    typeFunctional M a k hs lam f T=typeFunctional M a k hs lam f U := by
  unfold typeFunctional
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun L=>congrArg (fun v : ℝ=>v*capWeight P G lam L)
    (normalizedFibre_cutoff_independent M a k hs L f T U hfT hfU))

/-- The literal all-types functional includes every supported positive
repetition and is independent of the ordinary supporting cutoff. -/
theorem nonsimpleFunctional_cutoff_independent (lam : ℝ) (f : ℝ→ℝ) (T U : ℝ)
    (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    nonsimpleFunctional M lam f T=nonsimpleFunctional M lam f U := by
  unfold nonsimpleFunctional
  apply tsum_congr
  intro q
  unfold typeContribution
  split_ifs with h
  · exact typeFunctional_cutoff_independent M q.1 q.2 h.1 lam f T U hfT hfU
  · rfl

/-- Exact literal source physical orthant formula. Clipping outside that
orthant neither alters the source integrand nor adds any measure support. -/
theorem typeFunctional_eq_source (a k : ℕ) (hs : Stable 0 (a+k))
    (lam : ℝ) (f : ℝ→ℝ) (T : ℝ) :
    typeFunctional M a k hs lam f T =
      (lam*(XR (densityY lam))^((a : ℤ)-1)/
        ((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k)) *
      ∫L : Fin k→ℝ in {L | ∀i,0<L i},normalizedFibre M a k hs L f T *
        ((∑j : Fin k,boundaryFactor (densityY lam) (L j)*
          ∏i∈Finset.univ.erase j,
            (WP.Task2.CoefficientsWindows.planarCapSeries P G (L i) (XR (densityY lam))).re)*∏i,L i) := by
  unfold typeFunctional
  congr 1
  have hz : ∀L : Fin k→ℝ,L∉{L | ∀i,0<L i} →
      normalizedFibre M a k hs L f T*capWeight P G lam L=0 := by
    intro L hL
    rw [normalizedFibre,rawFibre_zero_nonpositive M a k hs L f T hL,mul_zero,zero_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae
  have hm : MeasurableSet {L : Fin k→ℝ | ∀i,0<L i} := by
    have he : {L : Fin k→ℝ | ∀i,0<L i}=⋂i : Fin k,{L : Fin k→ℝ | 0<L i} := by ext L;simp
    rw [he]
    exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))
  filter_upwards [ae_restrict_mem hm] with L hL
  rw [capWeight_eq_source P G lam L hL]

end WP.V5.Stage1.NonsimpleFunctional
