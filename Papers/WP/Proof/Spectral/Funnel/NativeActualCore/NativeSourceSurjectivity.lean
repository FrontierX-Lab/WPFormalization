import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Every point of the SAME original positive-boundary G fiber has a genuine
actual marked representative, by the source's exact moduli equivalence. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.NativeActualCoreProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  {W0 : ClassicalWPSource B0}

/-- No selected rho or decoder is assumed. This is the actual quotient
surjectivity followed by the already fixed SAME-G measurable equivalence. -/
theorem nativeSourcePoint_surjective (D : ClassicalBorderedSlices W0)
    (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k→ℝ) (hx : ∀ i, 0<x i) :
    Function.Surjective (nativeSourcePoint D h a k hs x hx) := by
  intro X
  let e := (D.typeSource h (a+k) hs).toOriginal (carrierBoundaryLengths a x)
    (carrier_lengths_nonnegative a x hx)
  obtain ⟨rho,hrho⟩ := Quot.exists_rep (e.symm X)
  refine ⟨rho,?_⟩
  change e (BorderedWP.toModuli rho)=X
  change BorderedWP.toModuli rho=e.symm X at hrho
  rw [hrho,e.apply_symm_apply]

end WP.V5.Spectral.NativeActualCoreProof
