import Papers.WP.Proof.Spectral.ModelSpectrum.SourceFunnelSpectrumFamily
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.FunnelActualCuspCount
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ActualAnnuli
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false
universe u v w
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CuspObservation
open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.MarkedTopologyProof
open WP.External WP.External.HyperbolicPacking WP.Geometry.HyperbolicCusps

/-- Noncompactness of the actual complete three-ended topological model.
This asserts no topology of a convex-core boundary. -/
theorem pantsInterior_not_compact : ¬IsCompact (univ : Set PantsInterior) := by
  intro h
  obtain ⟨R,hR⟩ := (h.image (continuous_subtype_val : Continuous
    (Subtype.val : PantsInterior → ℂ))).isBounded.exists_norm_le
  let z : ℂ := (|R|+2 : ℝ)
  have h0 : z ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    simp only [z,Complex.ofReal_re,Complex.zero_re] at this
    linarith [abs_nonneg R]
  have h1 : z ≠ 1 := by
    intro hz
    have := congrArg Complex.re hz
    simp only [z,Complex.ofReal_re,Complex.one_re] at this
    linarith [abs_nonneg R]
  have hz := hR z ⟨⟨z,h0,h1⟩,mem_univ _,rfl⟩
  simp only [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ |R|+2)] at hz
  linarith [le_abs_self R]

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

theorem source_model_noncompact_and_cusp (D : ClassicalBorderedSlices W0)
    (hs : WP.Stable 0 3) (s : Waist) :
    ¬IsCompact (univ : Set (ActualPDE.Surface (actualFunnelGroup s))) ∧
      Nonempty (ParabolicCuspClass (actualFunnelGroup s)) := by
  let x : Fin 1 → ℝ := fun _ => s.val
  have hx : ∀ i,0 < x i := fun _ => s.property
  let T := W0.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_hρ⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  obtain ⟨e⟩ := literal_funnel_three_ended T.reference T.referencePeripheral T.pants x hx rho
  constructor
  · intro h
    apply pantsInterior_not_compact
    have he : e '' (univ : Set (FunnelOrbit (x 0))) = univ :=
      by simpa only [Set.image_univ] using (Set.range_eq_univ.mpr e.surjective)
    rw [←he]
    exact h.image e.continuous
  · have hcard := ActualCuspCountProof.actual_funnel_cuspClass_card
      T.reference T.referencePeripheral T.pants x hx rho
    change Nat.card (ParabolicCuspClass (actualFunnelGroup s)) = 2 at hcard
    exact (Nat.card_pos_iff.mp (by rw [hcard]; norm_num)).1

end WP.V5.Stage1.CuspObservation
