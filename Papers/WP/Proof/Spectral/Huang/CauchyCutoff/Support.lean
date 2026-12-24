import Papers.WP.Proof.Spectral.V5CauchyJumpStatements

/-! Genuine support locality from the EXISTING approved compact Cauchy
statement; no new classical leaf or paper-specific transform is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CauchyCutoff
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology Distributions

lemma compact_distribution_vanishes_off_support (T : ComplexDistribution)
    (hc : IsCompact (Distribution.dsupport (fun phi : RealTest => T phi))) :
    Distribution.IsVanishingOn (fun phi : RealTest => T phi)
      (Distribution.dsupport (fun phi : RealTest => T phi))ᶜ := by
  obtain ⟨B, _hrep, han, _hjump, hvan⟩ := compact_distribution_cauchy_jump T hc
  let S := Distribution.dsupport (fun phi : RealTest => T phi)
  let U : Set ℂ := (Complex.ofReal '' S)ᶜ
  have hU : IsOpen U := (hc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hv := hvan U hU ⟨B, han, fun _ _ _ => rfl⟩
  have he : {x : ℝ | (x : ℂ) ∈ U} = Sᶜ := by
    ext x
    simp only [U, mem_ofPred_eq, mem_compl_iff, mem_image, Complex.ofReal_inj, exists_eq_right]
  rwa [he] at hv

lemma pairing_congr_of_equal_near_support (T : ComplexDistribution)
    (hc : IsCompact (Distribution.dsupport (fun phi : RealTest => T phi)))
    (phi psi : RealTest)
    (heq : ∀ x ∈ Distribution.dsupport (fun phi : RealTest => T phi),
      (phi : ℝ → ℝ) =ᶠ[𝓝 x] (psi : ℝ → ℝ)) : T phi = T psi := by
  have hs : tsupport (phi-psi : RealTest) ⊆
      (Distribution.dsupport (fun phi : RealTest => T phi))ᶜ := by
    intro x hx hxS
    have hz : (fun y : ℝ => phi y-psi y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [heq x hxS] with y hy
      rw [hy, sub_self]
    have hn : x ∉ tsupport (fun y : ℝ => phi y-psi y) :=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    exact hn hx
  have hz := compact_distribution_vanishes_off_support T hc (phi-psi) hs
  change T (phi-psi) = 0 at hz
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

end WP.V5.Spectral.CauchyCutoff
