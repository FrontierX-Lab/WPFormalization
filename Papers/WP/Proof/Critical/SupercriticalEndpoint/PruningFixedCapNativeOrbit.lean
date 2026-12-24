import Papers.WP.Proof.Local.BorderedSource.ActualCapOrbitEquivalence
import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitClosedCutoff
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The fixed reference word selects the literal labelled native cutoff
throughout the original positive-cuff Weil–Petersson family. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (SimpleTrace intrinsicInterior)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel.CompleteFiniteType

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
  {M : HuangBorderedModuliFamily.{u,v,w} G}
  (N : ClassicalBorderedWPSource W M) (k : ℕ) (hk : Stable 0 (k+1))

local notation "S₀" => W.typeData 0 (k+1) hk
local notation "R" => ClassicalWPTypeSource.reference S₀
local notation "P₀" => ClassicalWPTypeSource.referencePeripheral S₀
local notation "M₀" => ClassicalWPTypeSource.markingGroup S₀

/-- One literal reference word works at all positive inherited cuff lengths.
On the original marked source its complete finite weighted test is the
physical native labelled sum. In particular every closed cutoff count is
Borel on the exact positive-boundary moduli quotient. -/
theorem original_fixed_cap_labelled_word_measure_test
    (l₀ : SL2Lift (Deck (R).val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l₀.group univ ≠ ⊤)
    (hg : geometricGenus l₀.group hf = 0)
    (I : Finset (Fin k)) (hI : 2 ≤ I.card) (hProper : I.card < k) :
    ∃ a : PSLAxis (R).val,
      (∀ (x : Fin 1 → ℝ) (hx : ∀ j, 0 < x j)
        (ρ : BorderedWP.MarkedRepresentation P₀ (carrierBoundaryLengths k x))
        (_l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
        [DiscreteTopology _l.group] [IsCancelSMul _l.group ℍ],
        ∃ b : PSLAxis (BorderedWP.markedImage ρ),
          b.deck = markedReferenceDeckEquiv ρ a.deck ∧ FixedCapAxisSplit hx ρ b I) ∧
      ∀ (x : Fin 1 → ℝ) (hx : ∀ j, 0 < x j) (d : ℝ),
      Measurable (referenceOrbitLengthTest (L:=carrierBoundaryLengths k x) M₀ a.deck
        (fun t => if t ≤ d then 1 else 0)) ∧
      ∀ (ρ : BorderedWP.MarkedRepresentation P₀ (carrierBoundaryLengths k x)) (F : ℝ → ℝ≥0∞),
        let Y := nativeAt N.slices M 0 k 1 hk x hx ρ
        let C := N.native.core 0 k 1 hk x hx ρ
        referenceOrbitLengthTest M₀ a.deck (fun t => if t ≤ d then F t else 0)
          (BorderedWP.toModuli ρ) =
        ∑ γ ∈ Y.model.curves.short d,
          if SimpleTrace Y.model γ ∧ Y.model.curves.trace γ ⊆ intrinsicInterior Y.model ∧
            FixedCapAxisSplit hx ρ (C.markedAxisEquiv.symm (Y.model.curves.representative γ)) I
          then F (Y.model.curves.length γ) else 0 := by
  classical
  obtain ⟨a,ha⟩ := actual_fixed_reference_word_for_marked_label_subset P₀ l₀ hCap hf hg I hI hProper
  obtain ⟨E,_,_⟩ := actual_reference_marked_loop_for_label_subset P₀ l₀ hCap hf hg I
  refine ⟨a,ha,?_⟩
  intro x hx d
  let Act := (N.slices.typeSource 0 (k+1) hk).family.action (carrierBoundaryLengths k x)
    (carrier_lengths_nonnegative k x hx)
  have hEquiv (ρ : BorderedWP.MarkedRepresentation P₀ (carrierBoundaryLengths k x)) :
      let Y := nativeAt N.slices M 0 k 1 hk x hx ρ
      let C := N.native.core 0 k 1 hk x hx ρ
      ∃ f : NativeFixedCapCurve hx ρ C I ≃ ReferenceWordOrbit M₀ a.deck,
        ∀ γ, referenceWordLength ρ (f γ).val = Y.model.curves.length γ.val := by
    dsimp only
    let Γ := BorderedWP.markedImage ρ
    let l := CoherentLift.classicalLift (Deck Γ) Γ.property.2
    let _ : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
    let _ : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
    let C := N.native.core 0 k 1 hk x hx ρ
    obtain ⟨m,D,hD⟩ := actual_single_cuff_boundary_catalogue S₀ x ρ l
    have hIndex : (Fin.natAdd k (0 : Fin 1) : Fin (k+1)) = Fin.last k := by apply Fin.ext; simp
    have hB (i : Fin m) : pslConjugateOrInverse
        (markedReferenceDeckEquiv ρ ((P₀).generator (Fin.natAdd k (0 : Fin 1)))) (D.axis i).deck := by
      rw [hIndex]
      exact hD i
    obtain ⟨f,hf⟩ := actual_fixed_cap_native_curve_equiv_reference_orbit hx ρ l₀ E l M₀ Act C
      D hB a I (ha x hx)
    exact ⟨f,fun γ => (hf γ).2⟩
  constructor
  · apply referenceOrbitLengthTest_le_measurable M₀ a.deck d
    intro ρ
    obtain ⟨f,hf⟩ := hEquiv ρ
    exact reference_cap_lt_window_finite hx ρ M₀ (N.native.core 0 k 1 hk x hx ρ) a.deck I f hf (d+1)
  · intro ρ F
    obtain ⟨f,hf⟩ := hEquiv ρ
    exact reference_cap_closed_cutoff_eq_native_finset_sum hx ρ M₀
      (N.native.core 0 k 1 hk x hx ρ) a.deck I f hf F d

end WP.V5.Stage1.PruningAttachment
