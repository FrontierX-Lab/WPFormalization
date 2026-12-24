import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The same original source marking carries native geodesic cut
incidences into the canonical coherent lift of the original WP sample. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 540000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

private theorem original_native_peripheral_pair_of_word
    (Γ Λ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
    [IsCancelSMul l.group ℍ] [IsCancelSMul k.group ℍ] {n : ℕ}
    (P : PeripheralSystem Γ n) (Q : PeripheralSystem Λ n) (f : Deck Γ ≃* Deck Λ) (j : Fin n)
    (q₀ : ParabolicCuspClass k.group) (hq₀ : q₀ = peripheralCuspClass Λ k Q j)
    (hWord : ∃ d : Deck Λ, f (P.generator j) = d*Q.generator j*d⁻¹) :
    ∃ (p : primitiveParabolics l.group) (q : primitiveParabolics k.group) (d : Deck Λ),
      peripheralCuspClass Γ l P j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
      q₀ = Quotient.mk (parabolicCuspSetoid k.group) q ∧
      IsParabolicPSL (l.equivalence p.val : PSL2) ∧
      f (l.equivalence p.val) = d*k.equivalence q.val*d⁻¹ := by
  obtain ⟨d,hd⟩ := hWord
  let p := peripheralPrimitive Γ l P j
  let q := peripheralPrimitive Λ k Q j
  have hp : l.equivalence p.val = P.generator j := l.equivalence.apply_symm_apply _
  have hq : k.equivalence q.val = Q.generator j := k.equivalence.apply_symm_apply _
  refine ⟨p,q,d,rfl,hq₀,?_,?_⟩
  · simpa only [hp] using P.parabolic j
  · rwa [hp,hq]

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance ambientDescriptorDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientDescriptorFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

variable (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "Λ" => SB.group g n hg X
local notation "Q" => ((S).sourceCusps X).peripheral
local notation "m" => chosenSourceLift (B).surface
local notation "hAreaΛ" => source_lift_finite_area (B).surface (hc g n X) (m)

/-- Any true ambient geometric marking with the correct original cusp
labels carries the complete labelled native descriptor of the reference
cut to the original coherent ambient lift. -/
theorem nonempty_original_ambient_native_descriptor_isomorphism
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (b : Fin r → PSLAxis Λ) (hb : IsSimpleCut Λ b)
    (f : Deck R ≃* Deck Λ) (hWord : ∀ i, (b i).deck = f (a i).deck)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hPeripheral : ∀ j : Fin n, ∃ d : Deck Λ, f ((P).generator j) = d*((Q).generator j)*d⁻¹) :
    let η := prescribedNativeTuple R l a
    let hη := prescribedNativeTuple_simple_disjoint R l a ha
    let κ := prescribedNativeTuple Λ (m) b
    let hκ := prescribedNativeTuple_simple_disjoint Λ (m) b hb
    Nonempty ((cutData l.group η hη.1 hη.2.1 hη.2.2
      (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)).Isomorphism
      (cutData (m).group κ hκ.1 hκ.2.1 hκ.2.2 hAreaΛ (β X))) := by
  refine nonempty_original_native_cut_isomorphism_of_marking R Λ a b ha hb l (m)
    (actual_reference_native_finite_area (S).reference l) hAreaΛ (peripheralCuspClassEquiv R l P) (β X)
    f hWord (S).reference.property.2 F hF hAct (fun j =>
      original_native_peripheral_pair_of_word R Λ l (m) P Q f j (β X j)
        (original_sourceCusp_label_eq_peripheralCuspClass A hc W₀ hg β hLabels X j)
        (hPeripheral j))

/-- The original ambient marking preserves the actual lifted incidence
spaces and records their exact descent to the original labelled cut. -/
theorem exists_original_ambient_native_marking_comparison
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (b : Fin r → PSLAxis Λ) (hb : IsSimpleCut Λ b)
    (f : Deck R ≃* Deck Λ) (hWord : ∀ i, (b i).deck = f (a i).deck)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hPeripheral : ∀ j : Fin n, ∃ d : Deck Λ, f ((P).generator j) = d*((Q).generator j)*d⁻¹) :
    let η := prescribedNativeTuple R l a
    let hη := prescribedNativeTuple_simple_disjoint R l a ha
    let κ := prescribedNativeTuple Λ (m) b
    let hκ := prescribedNativeTuple_simple_disjoint Λ (m) b hb
    let U := orderedCut l.group η
    let hAreaR := actual_reference_native_finite_area (S).reference l
    let βR := peripheralCuspClassEquiv R l P
    let D₀ := cutData l.group η hη.1 hη.2.1 hη.2.2 hAreaR βR
    let D₁ := cutData (m).group κ hκ.1 hκ.2.1 hκ.2.2 hAreaΛ (β X)
    let J₀ := componentEquiv l.group η hη.1 hη.2.1 hη.2.2 hAreaR βR
    let J₁ := componentEquiv (m).group κ hκ.1 hκ.2.1 hκ.2.2 hAreaΛ (β X)
    ∃ (E : Vertex R a ≃ Vertex Λ b)
      (hE : ∀ (d : Deck R) (v : Vertex R a),
        E (componentAction R a d v) = componentAction Λ b (f d) (E v))
      (I : D₀.Isomorphism D₁),
      (∀ (v : Vertex R a) (wall : LiftedWall R a),
        wall.val ⊆ frontier (componentRegion R a v) ↔
          (originalTransportedWallEquiv R Λ a b ha hb f hWord wall).val ⊆ frontier (componentRegion Λ b (E v))) ∧
      ∀ v : FiniteCut.GlobalFactory.Components l.group U,
        J₁.symm (I.vertexEquiv (J₀ v)) = originalTransportedNativeVertexEquiv R Λ a b ha hb f E hE l (m) v := by
  exact exists_original_native_cut_marking_comparison R Λ a b ha hb l (m)
    (actual_reference_native_finite_area (S).reference l) hAreaΛ (peripheralCuspClassEquiv R l P) (β X)
    f hWord (S).reference.property.2 F hF hAct (fun j =>
      original_native_peripheral_pair_of_word R Λ l (m) P Q f j (β X j)
        (original_sourceCusp_label_eq_peripheralCuspClass A hc W₀ hg β hLabels X j)
        (hPeripheral j))

end WP.V5.GenuineChildCut
