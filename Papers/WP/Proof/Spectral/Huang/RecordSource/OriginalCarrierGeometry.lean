import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalOrbitalAllCutoffs
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalSourceMean.Orbital

/-! Build the original orbital geometry from the actual cutting laws. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory Filter WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.CriticalCountProof
open scoped _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (hSimple : ∀ g n (X : G.Moduli g n (fun _ => 0)) (α : H.Primitive g n X),
    H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))

set_option maxHeartbeats 0 in
-- The definition assembles the original orbital integral and fibre laws from actual cut data.
include MI N hSimple in
/-- On the original compatible normal geometry, the full orbital expectation
formula and its finite-cutoff integrability are theorems from the actual cuts. -/
def originalHuangCarrierGeometryOfNativeCuts : HuangCarrierGeometry G H where
  ambient := A
  complete_domain := hcA
  simple_iff := hSimple
  bordered := M
  orbital_integrable g n hg f T B hf := original_orbital_integrable_all_cutoffs A hcA Top MI
    (n := n) hg (hSimple g n) f T B hf
  fibre_integrable h a k hs hk x hx f T B hf := by
    obtain ⟨_,_,hFibre⟩ := Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W₀ Slices M N
    exact ((hFibre h a k hs hk f T B hf).2 x hx).1
  fibre_measurable h a k hs f T B hf := by
    by_cases hk : 1 ≤ k
    · obtain ⟨_, _, hFibre⟩ :=
        Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W₀ Slices M N
      exact (hFibre h a k hs hk f T B hf).1
    · have hZero : k = 0 := by omega
      subst k
      let b := huangCarrierFibre G M h a 0 hs 0 f T
      have hb : (fun x => huangCarrierFibre G M h a 0 hs x f T) = fun _ => b := by
        funext x
        exact congrArg (fun x => huangCarrierFibre G M h a 0 hs x f T) (Subsingleton.elim x 0)
      rw [hb]
      exact measurable_const
  exact_orbital_formula g n hg f T B hf hCut :=
    (actual_original_orbital_formula_of_native_cuts A hcA W₀ Slices M N Top MI
      (n := n) hg (hSimple g n) f T B hf hCut).2

set_option maxHeartbeats 0 in
-- The remainder proof specializes the native carrier geometry to the original spectral cutoff.
include MI N hSimple in
/-- The original Critical orbital estimate on one compatible native source.
Its canonical coefficients are the literal expectation limits. -/
theorem original_critical_orbital_remainder_of_native_cuts (E : ℝ) (hE : 0 < E) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ K : ℕ, 1 ≤ K ∧
      ∀ᶠ g : ℕ in atTop, ∀ (n R : ℕ) (f : ℝ → ℝ) (T B : ℝ),
        HuangTest f T B → (n + 1 : ℝ) ≤ E * Real.sqrt g →
        (huangOrder R T : ℝ) ≤ (g : ℝ) ^ θ →
        huangOrbitalRemainder G H (actualLimitCoefficients G H) g n R f T ≤
          ((K * huangOrder R T : ℕ) : ℝ) ^ (K * huangOrder R T) /
            (g : ℝ) ^ (R + 1) * (n + 1 : ℝ) ^ (R + 2) * Real.exp (3 * T) * B := by
  let C := originalHuangCarrierGeometryOfNativeCuts A hcA W₀ Slices M N Top MI hSimple
  exact NormalSourceMean.critical_actual_orbital_remainder G H C SB W₀ ⟨Slices,N⟩ E hE

end WP.V5.Spectral.TypedCarrier
