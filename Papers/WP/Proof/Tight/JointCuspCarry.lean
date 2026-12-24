import Papers.WP.Proof.Tight.JointCuspTag
import Papers.WP.Proof.Tight.JointCuspAssemble
import Papers.WP.Proof.Local.CutTree.EllipticAxes

/-! Returning a disjoint simple axis to an original chamber and extending
compatible dihedral representations across all the actual stabilizers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut.CuspCarry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.CuspLabels


open WP.V5.Stage1.CoherentLift WP.V5.Local.BasedCarrier

open MulAction PantsHolonomy

section Data
variable {n k : ℕ} {Δ : SurfaceGroup}
  (u : Fin k → PSLAxis Δ) (D : MulticurveCutData n k)
  (S : Fin D.components → CofiniteSurfaceGroup)
  (Q : ∀ c, PeripheralSystem (S c).val (D.boundaryCount c))
  (j : ∀ c, Deck (S c).val →* Deck Δ)

def Coverage : Prop :=
  ∀ y : ActualSimpleOriginalCurve Δ,
    (∀ i, Disjoint (pslAxisTrace Δ (u i)) (pslAxisTrace Δ y.val)) →
    ∃ c, ∃ x : ActualSimpleOriginalCurve (S c).val,
      pslConjugateOrInverse y.val.deck (j c x.val.deck)

def Extend : Prop :=
  ∀ (φ : ∀ c, Deck (S c).val →* D3) (q : Fin k → Prop),
    (∀ c (s : {i : Fin k × Fin 2 // D.edgeVertex i = c}),
      IsConj (φ c ((Q c).generator (Fintype.equivFin (D.Boundary c) (.inr s))))
        (code (q s.val.1))) →
    ∃ F : Deck Δ →* D3, ∀ c x, F (j c x) = 1 ↔ φ c x = 1

def Ready : Prop := Coverage u D S j ∧ Extend D S Q j

lemma transport (v : Fin k → PSLAxis Δ)
    (he : ∀ i, pslConjugateOrInverse (v i).deck (u i).deck)
    (h : Ready u D S Q j) : Ready v D S Q j := by
  refine ⟨fun y hy => h.1 y (fun i => ?_), h.2⟩
  rw [pslAxisTrace_eq_of_conjugateOrInverse (v i) (u i) (he i)]
  exact hy i

variable (B : Fin D.components → Vertex Δ u)
  (ho : ∀ v : Vertex Δ u, ∃ c, ∃ d : Deck Δ, v = d • B c)
  (hu : ∀ i j (d : Deck Δ), d • B i = B j → i = j)

lemma translate (y : ActualSimpleOriginalCurve Δ) (d : Deck Δ) :
    ∃ z : ActualSimpleOriginalCurve Δ, z.val = signedTranslatedPSLAxis y.val d false := by
  let z := signedTranslatedPSLAxis y.val d false
  refine ⟨⟨z, ?_⟩, rfl⟩
  intro a ha b hb he
  apply y.property ha hb
  change projection Δ (d • y.val.axis a) = projection Δ (d • y.val.axis b) at he
  rw [projection_smul, projection_smul] at he
  exact he

include ho in
theorem coverage
    (hr : ∀ c (y : ActualSimpleOriginalCurve Δ), range y.val.axis ⊆ componentRegion Δ u (B c) →
      ∃ x : ActualSimpleOriginalCurve (S c).val, y.val.deck = j c x.val.deck) :
    Coverage u D S j := by
  intro y hy
  have hop (t) : y.val.axis t ∈ CutTree.cutOpen Δ u := by
    change projection Δ (y.val.axis t) ∉ downstairsCut Δ u
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hy i) hi ⟨_, mem_range_self t, rfl⟩
  obtain ⟨v, hv⟩ := continuous_axis_in_component Δ u y.val.axis y.val.isometry.continuous hop
  obtain ⟨c, d, hd⟩ := ho v
  obtain ⟨z, hz⟩ := translate y d⁻¹
  have hc : range z.val.axis ⊆ componentRegion Δ u (B c) := by
    rw [hz, signedTranslatedPSLAxis_range]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have ht := hv t
    rw [hd] at ht
    change _ ∈ componentRegion Δ u (componentAction Δ u d (B c)) at ht
    rw [componentRegion_move] at ht
    obtain ⟨w, hw, hwe⟩ := ht
    rw [← hwe]
    change ((d : PSL2)⁻¹ • ((d : PSL2) • w)) ∈ _
    rw [inv_smul_smul]
    exact hw
  obtain ⟨x, hx⟩ := hr c z hc
  refine ⟨c, x, ?_⟩
  rw [← hx, hz]
  exact ⟨d⁻¹, Or.inl rfl⟩

include ho hu in
theorem extend (hs : IsSimpleCut Δ u)
    (J : ∀ c, Deck (S c).val ≃* stabilizer (Deck Δ) (B c))
    (hj : ∀ c x, (J c x).val = j c x)
    (hp : ∀ c i (d : Deck Δ) (x : Deck (S c).val),
      j c x = d * (u i).deck * d⁻¹ →
      ∃ s : {a : Fin k × Fin 2 // D.edgeVertex a = c}, s.val.1 = i ∧
        pslConjugateOrInverse x ((Q c).generator (Fintype.equivFin (D.Boundary c) (.inr s)))) :
    Extend D S Q j := by
  intro φ q h
  let f := fun c => (φ c).comp (J c).symm.toMonoidHom
  have he (c) (i : Fin k) (d : Deck Δ)
      (hd : (d * (u i).deck * d⁻¹) • B c = B c) :
      IsConj (f c ⟨d * (u i).deck * d⁻¹, hd⟩) (code (q i)) := by
    let b : stabilizer (Deck Δ) (B c) := ⟨d * (u i).deck * d⁻¹, hd⟩
    have hb := (hj c ((J c).symm b)).symm.trans (congrArg Subtype.val ((J c).apply_symm_apply b))
    obtain ⟨s, hi, hs⟩ := hp c i d _ hb
    have h₀ := h c s
    rw [hi] at h₀
    exact label_value (φ c) hs h₀
  obtain ⟨F, hF⟩ := CuspAssemble.cut Δ u hs B ho hu (code ∘ q) f he
  refine ⟨F, fun c x => ?_⟩
  have hc : IsConj (F (J c x).val) (φ c ((J c).symm (J c x))) := hF c (J c x)
  rw [(J c).symm_apply_apply, hj] at hc
  obtain ⟨a, ha⟩ := isConj_iff.mp hc
  rw [← ha]
  constructor
  · intro h₁
    rw [h₁, mul_one, mul_inv_cancel]
  exact (map_eq_one_iff (MulAut.conj a) (MulAut.conj a).injective).mp

end Data
end WP.V5.GenuineChildCut.CuspCarry
end
