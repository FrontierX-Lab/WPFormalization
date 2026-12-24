import Papers.WP.Proof.Tight.JointCuspWindow
import Papers.WP.Proof.Tight.JointCuspSmallKernel

/-! The zero-period criterion only needs information about the original
peripheral labels of the two-ended planar filling. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCylinder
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
open CuspLens

variable {p k n : ℕ} {R S : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (Q : PeripheralSystem S.val n) (i j : Fin n) (m : ℕ)
  (ι : Deck S.val →* Deck R.val)

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "f₀" => ρ.val.hom
local notation "A" d:max => (f₀) (ι d)

lemma lift (W : ℍ ≃ₜ ℍ) (hW : ∀ (d : Deck S.val) (z : ℍ),
    W ((d : PSL2) • z) = (ι d : PSL2) • W z)
    (d : Deck S.val) (hd : Embedded (ι d)) : Embedded d := by
  obtain ⟨F, hF, hi⟩ := hd
  let T : C(I, ℍ) := ⟨fun t => W.symm (F t), W.symm.continuous.comp F.continuous⟩
  have hT (t : I) : W (T t) = F t := W.apply_symm_apply _
  refine ⟨T, W.injective ?_, ?_⟩
  · rw [hT, hW, hT, hF]
  intro t ht s hs he
  obtain ⟨g, hg⟩ := (projection_eq_iff S.val (T t) (T s)).mp he
  apply hi ht hs
  apply (projection_eq_iff R.val (F t) (F s)).mpr
  refine ⟨ι g, ?_⟩
  change (ι g : PSL2) • F t = F s
  change (g : PSL2) • T t = T s at hg
  rw [← hT t, ← hW, hg, hT]

def Annular (b : ActualSimpleOriginalCurve (G))
    (c : Vertex (G) (CuspGuard.singleton b.val)) : Prop :=
  i ≠ j ∧
  (∃ W : ℍ ≃ₜ ℍ, ∀ (d : Deck S.val) (z : ℍ), W ((d : PSL2) • z) = (ι d : PSL2) • W z) ∧
  (∀ d : Deck R.val, componentAction (G) (CuspGuard.singleton b.val) ((e₀) d) c = c ↔
    ∃ u, ι u = d) ∧
  (ι (Q.generator i) = (e₀).symm b.val.deck ∨ ι (Q.generator i) = ((e₀).symm b.val.deck)⁻¹) ∧
  ∀ u, u ≠ i → u ≠ j → word P m (ι (Q.generator u)) = word P m 1

def zero (H : C(ℍ, ℂ)) : Subgroup (Deck S.val) where
  carrier := {d | ∀ z, H ((A d) • z) = H z}
  one_mem' := by
    intro z
    rw [map_one, map_one, one_smul]
  mul_mem' := by
    intro d e hd he z
    rw [map_mul, map_mul, mul_smul, hd, he]
  inv_mem' := by
    intro d hd z
    rw [map_inv, map_inv]
    exact (hd (((A d) : PSL2)⁻¹ • z)).symm.trans (by rw [smul_inv_smul])

lemma normal (H : C(ℍ, ℂ))
    (h : ∀ d : Deck S.val, ∃ v, ∀ z, H ((A d) • z) = H z + v) : (zero L ρ ι H).Normal := by
  constructor
  intro d hd e z
  obtain ⟨v, hv⟩ := h e
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, mul_smul, mul_smul,
    hv, hd, ← hv, smul_inv_smul]

theorem vanishing (D : ReferencePants S Q 0)
    (b : ActualSimpleOriginalCurve (G)) (c : Vertex (G) (CuspGuard.singleton b.val))
    (h : Annular L ρ Q i j m ι b c) (H : C(ℍ, ℂ))
    (hA : ∀ d : Deck S.val, ∃ v, ∀ z, H ((A d) • z) = H z + v)
    (hN : ∀ u, Q.generator u ∈ zero L ρ ι H ↔ u ≠ i ∧ u ≠ j) :
    Vanishing L ρ m b c H := by
  obtain ⟨hij, ⟨W, hW⟩, hf, _, hfree⟩ := h
  intro d hd hc he
  obtain ⟨u, rfl⟩ := (hf d).mp hc
  let N := zero L ρ ι H
  let M := (Subgroup.normalClosure (CuspDefect.freeSet P m)).comap ι
  let _ : N.Normal := normal L ρ ι H hA
  have hNM (a) (ha : Q.generator a ∈ N) : Q.generator a ∈ M :=
    (word_one P m _).mp (hfree _ ((hN a).mp ha).1 ((hN a).mp ha).2)
  apply (word_one P m _).mpr
  exact CuspSmallKernel.simple N M Q D i j hij (fun a hi hj => (hN a).mpr ⟨hi, hj⟩)
    hNM u (CuspCylinder.lift ι W hW u hd) he

end WP.V5.GenuineChildCut.CuspCylinder
end
