import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsIsometricGood
import Papers.WP.Proof.Local.GenuineCutModuli.ActualBorelFixedGluing

/-! Two geometric realizations of a single marked class carry all labelled cuffs together. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z


open WP.V5.Local.CoreEndsDictionary
variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

variable {g n k : ℕ} (o : PantsStarOrbit (actualCanonicalWPMulticurveTopology I hI) g n k)
  (hg : 2 ≤ g)
local notation "hs" => (show Stable g n by have := hg; unfold Stable; omega)
local notation "hc" => (AC).complete_domain
local notation "D₀" => (T₀).cut o.val
local notation "β₀" => actualCanonicalWPWindowCuspLabels I hI g n hs
local notation "S₀" => (W₀).typeData g n hs
local notation "WPPoint" w:max => ActualPoint (A) (hc) (β₀) (D₀) w

open WP.V5.Local.BasedCarrier
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I hI
local notation "M₀" => MarkedClass (S₀).referencePeripheral
local notation "point[" p "]" =>
  (⟨(p).1,((A).primitiveEquiv g n (p).1).symm ∘ (p).2.val.val,
    (actual_canonical_WP_window_descriptor_iff_orbit I hI hs o.val (p).1 (p).2.val).mp
      (p).2.property⟩ : FixedBorderPantsPoint o)

open WP.V5.Critical.DisjointPants WP.V5.Stage1.MovingEdgeBoundaryCost
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.OriginalIntersections

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel

local notation "Λ[" p "]" => (B₀).group g n hs (p).1
local notation "Tr[" w "," p "," a "]" =>
  OriginalMarkedWindowTransport (A) (hc) (W₀) hs (β₀) (D₀) w p a

private theorem mapped_deck_eq {Γ Δ : SurfaceGroup} (f : Deck Γ ≃* Deck Δ)
    (E : DeckIsometry) (he : ∀ a : Deck Γ, pslToIsometryHom (f a) =
      MulAut.conj E (pslToIsometryHom a)) :
    IsometricDeckConjugacy Γ Δ E := by
  ext t
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨f ⟨a,ha⟩,(f ⟨a,ha⟩).property,he ⟨a,ha⟩⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha⟩ := f.surjective ⟨b,hb⟩
    refine ⟨_,⟨a,a.property,rfl⟩,?_⟩
    exact (he a).symm.trans (congrArg (fun x : Deck Δ => pslToIsometryHom x.val) ha)

set_option maxHeartbeats 1500000 in
-- The isometry depends on the two marked representatives but never on a cuff label.
theorem actual_star_same_marking
    (a : Fin k → PSLAxis (S₀).reference.val) {w v : ℝ} (p : WPPoint w) (q : WPPoint v)
    (U : Tr[w,p,a]) (V : Tr[v,q,a])
    (h : FN.toMarkedClass U.marked = FN.toMarkedClass V.marked) :
    ∃ (E : DeckIsometry) (j : IsometricDeckConjugacy (Λ[p]) (Λ[q]) E),
      ∀ i, isometricDeckEquiv (Λ[p]) (Λ[q]) E j (U.axes i).deck = (V.axes i).deck := by
  obtain ⟨b,hb⟩ := original_marked_class_same_words h
  let e := V.conjugator * b⁻¹ * U.conjugator⁻¹
  let E := pslToIsometryHom e
  let f := U.deckEquiv.symm.trans V.deckEquiv
  have he (d : Deck (Λ[p])) : pslToIsometryHom (f d) = MulAut.conj E (pslToIsometryHom d) := by
    obtain ⟨x,rfl⟩ := U.deckEquiv.surjective d
    have hh : (f (U.deckEquiv x) : PSL2) = e * (U.deckEquiv x : PSL2) * e⁻¹ := by
      change (V.deckEquiv (U.deckEquiv.symm (U.deckEquiv x)) : PSL2) = _
      rw [U.deckEquiv.symm_apply_apply,V.holonomy,U.holonomy,hb]
      dsimp only [e]
      group
    rw [hh,map_mul,map_mul,map_inv]
    rfl
  let j := mapped_deck_eq f E he
  refine ⟨E,j,?_⟩
  intro i
  apply Subtype.ext
  apply pslToIsometryHom_injective
  rw [isometricDeckEquiv_hom,← he,U.word,V.word]
  exact congrArg (fun z => pslToIsometryHom (V.deckEquiv z : PSL2))
    (U.deckEquiv.symm_apply_apply _)

end WP.V5.Stage1.LiteralCutTransplant
