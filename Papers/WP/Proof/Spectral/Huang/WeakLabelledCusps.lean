import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Spectral.Cusps.CanonicalCofiniteAtlas
import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace

/-! The effective labelled cusp atlas of the original ambient quotient.
The parity of the Euler characteristic supplies a cusp for odd marking count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.V5.Spectral
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativePantsCatalogue
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving.Cusps WP.V5.Spectral.DetectorProof

namespace WP.V5.AmbientSpectral

theorem weak_deck_regularity (S : QuotientSurface.{u}) : DeckRegularity S :=
  ⟨CollarLifted.actual_sourceDeck_discrete S, CollarLifted.actual_sourceDeck_torsionFree S⟩

private theorem actual_lift_labels (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) :
    Nonempty (LabelledCuspGeometry Γ (cuspNumber l.group)) := by
  classical
  let : Finite (ParabolicCuspClass l.group) := finite_parabolicCuspClass l.group hf
  let e : Fin (cuspNumber l.group) ≃ ParabolicCuspClass l.group :=
    (Finite.equivFin (ParabolicCuspClass l.group)).symm
  choose γ F hC hF using exists_unit_cusp_class_frame l.group
  let atlas := cofiniteCuspAtlasOfUnitFrames l.group hf e (γ ∘ e) (F ∘ e)
    (fun j => hC (e j)) (fun j => hF (e j))
  obtain ⟨P,hP⟩ := exists_peripheralSystem_of_cusp_representatives Γ l
    (cuspNumber l.group) e (γ ∘ e) (fun j => hC (e j))
  exact ⟨⟨l,inferInstance,inferInstance,atlas,Equiv.refl _,P,
    fun j => congrArg Subtype.val (hP j)⟩⟩

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  (g n : ℕ)

theorem weak_labelled_cusps (_hg : 3 ≤ g) (hn : Odd n) (X : G.Moduli g n (fun _ => 0)) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * g + n ∧ Nonempty (LabelledCuspGeometry
      (sourceGroup (A.ambient.model g n X).surface
        (weak_deck_regularity (A.ambient.model g n X).surface)) c) := by
  let B := A.ambient.model g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let hb := A.complete_domain g n X
  let hf := source_lift_finite_area B.surface hb l
  have he := B.euler_eq
  change B.negativeEuler + 2 = 2 * B.genus + B.cusps + B.boundaries at he
  rw [(A.ambient.topology g n X).1, (A.ambient.topology g n X).2,
    A.ambient.cusped g n X, Nat.add_zero] at he
  have hIso := (sourceIsometry_area B.surface hb l).measure_preimage (s := univ)
    MeasurableSet.univ
  rw [Set.preimage_univ, B.gauss_bonnet, geometric_gauss_bonnet l.group hf] at hIso
  have hReal := congrArg ENNReal.toReal hIso
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hReal
  have hN : negativeEuler l.group hf = B.negativeEuler := by
    exact_mod_cast mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hReal
  have he' := negativeEuler_eq l.group hf
  obtain ⟨k,hk⟩ := hn
  refine ⟨cuspNumber l.group, by omega, by omega, ?_⟩
  exact actual_lift_labels (sourceGroup B.surface (weak_deck_regularity B.surface)) l hf

end WP.V5.AmbientSpectral
