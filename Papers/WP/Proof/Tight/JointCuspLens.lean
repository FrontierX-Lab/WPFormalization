import Papers.WP.Proof.Tight.JointCuspOrient
import Papers.WP.Proof.Tight.JointCuspChord

/-! The chord cut out by the developing coordinate produces a genuine
simple loop in the original marked surface, with exactly zero lifted period. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspLens
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner

lemma push {Γ Λ : SurfaceGroup} (f : Deck Γ →* Deck Λ)
    {a b : Deck Γ} (he : pslConjugateOrInverse a b) : pslConjugateOrInverse (f a) (f b) := by
  obtain ⟨c, hc|hc⟩ := he
  · exact ⟨f c, Or.inl (by rw [hc, map_mul, map_mul, map_inv])⟩
  exact ⟨f c, Or.inr (by rw [hc, map_mul, map_mul, map_inv, map_inv])⟩

variable {p k g : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (E : ReferencePants R P g) (j : Fin (pantsDimension g (p + (k + 1))))
  (m : ℕ) (y : ActualSimpleOriginalCurve R.val)

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "w" => E.axis j
local notation "f₀" => ρ.val.hom

def Vanishing (b : ActualSimpleOriginalCurve (G))
    (c : Vertex (G) (CuspGuard.singleton b.val)) (H : C(ℍ, ℂ)) : Prop :=
  ∀ d : Deck R.val, Embedded d →
    componentAction (G) (CuspGuard.singleton b.val) ((e₀) d) c = c →
    (∀ z, H ((f₀) d • z) = H z) → word P m d = word P m 1

lemma translated_clear {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)
    (d : Deck Γ) (s t : ℝ) (h : Clear b a s t) :
    Clear b (forward a d) s t := by
  refine ⟨h.1, h.2.1, fun u hu => ?_⟩
  rw [CuspOrient.trace]
  exact h.2.2 _ hu

set_option maxHeartbeats 1800000 in
-- Pull the oriented pair to a common lift of the reference cuff.
theorem bigon (a b : ActualSimpleOriginalCurve (G))
    (ha : a.val.deck = (e₀) (w).deck) (hb : b.val.deck = (e₀) y.val.deck)
    (c : Vertex (G) (CuspGuard.singleton b.val)) (H : C(ℍ, ℂ))
    (hH : Coordinates b c H) (hV : Vanishing L ρ m b c H)
    (hN : Nontrivial (DownstairsVertex (G) (CuspGuard.singleton b.val)))
    (hc : range b.val.axis ⊆ frontier (CutTree.componentRegion (G) (CuspGuard.singleton b.val) c))
    (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck)
    (hne : (CuspHits.times b a).Nonempty) : CuspBigon.Bigon L ρ E j m y := by
  obtain ⟨d, e, k, s, t, u, v, hA, hB, he, hk, hK, hK'⟩ :=
    CuspChord.close a b c H hH hN hc h hne
  obtain ⟨z, r, l, hz, hu, hv, hZ⟩ := orient a b e u v hB
  let D := (e₀).symm k
  have hD : (e₀) D = k := (e₀).apply_symm_apply k
  have hD' : (f₀) D = (k : PSL2) := congrArg Subtype.val hD
  have hse : (forward a d).val.axis s = (f₀) D • z.val.axis r := by
    rw [hu, hD']
    exact hk
  have hte : (forward a d).val.axis t = z.val.axis l := he.trans hv.symm
  have hd := CuspOrient.loop ρ (forward a d) z s t r l hA.1 hA.2.1
    (translated_clear a z d r l hZ) hte D hse
  have hm := hV D hd (by rw [hD]; exact hK) (by rw [hD']; exact hK')
  let J := (e₀).symm d
  have hJ : (f₀) J = (d : PSL2) := congrArg Subtype.val ((e₀).apply_symm_apply d)
  let Z := forward z d⁻¹
  let Y := (e₀).symm Z.val.deck
  have hY : pslConjugateOrInverse y.val.deck Y := by
    have hp : pslConjugateOrInverse b.val.deck Z.val.deck :=
      pslConjugateOrInverse_equivalence.trans hz ⟨d⁻¹, Or.inl rfl⟩
    rw [hb] at hp
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      push (e₀).symm.toMonoidHom hp
  refine ⟨a, Z, Y, J⁻¹ * D * (J⁻¹)⁻¹, s, t, r, l, ha, ((e₀).apply_symm_apply _).symm,
    hY, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show word P m (J⁻¹ * D * (J⁻¹)⁻¹) = word P m D from
      (Quot.sound (Or.inl ⟨J⁻¹, Or.inl rfl⟩) : word P m D = _).symm).trans hm
  · change a.val.axis t = ((d⁻¹ : Deck (G)) : PSL2) • z.val.axis l
    rw [← hte, Subgroup.coe_inv]
    exact (inv_smul_smul (d : PSL2) _).symm
  · change a.val.axis s = _ • ((d⁻¹ : Deck (G)) : PSL2) • z.val.axis r
    rw [map_mul, map_mul, map_inv, map_inv, map_inv, hJ, Subgroup.coe_inv, mul_smul, mul_smul,
      inv_inv, smul_inv_smul, ← hse]
    exact (inv_smul_smul (d : PSL2) _).symm
  · refine ⟨hA.1, hA.2.1, fun q hq => ?_⟩
    have hEq : pslAxisTrace (G) Z.val = pslAxisTrace (G) b.val :=
      pslAxisTrace_eq_of_conjugateOrInverse b.val Z.val
        (pslConjugateOrInverse_equivalence.trans hz ⟨d⁻¹, Or.inl rfl⟩)
    rw [hEq]
    exact hA.2.2 _ hq
  refine ⟨hZ.1, hZ.2.1, fun q hq => ?_⟩
  change projection (G) (d⁻¹ • z.val.axis q) ∉ _
  rw [projection_smul]
  exact hZ.2.2 _ hq

end WP.V5.GenuineChildCut.CuspLens
end
