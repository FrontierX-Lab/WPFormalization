import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopSimple

/-! Straightening preserves the based generators of pairwise distinct loops. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Walk

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.WordMinimum
open scoped unitInterval


variable {Γ : SurfaceGroup} {r : ℕ} (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "δ" => l.equivalence.symm
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

theorem straightens (b : Fin r → Deck Γ)
    (f : ∀ i, Loop l.group (δ (b i))) (h : ∀ i, IsAxial (b i : PSL2))
    (hd : ∀ i j, i ≠ j → Disjoint (f i).trace (f j).trace)
    (hn : ∀ i j, i ≠ j → ¬ pslConjugateOrInverse (b i) (b j)) :
    ∃ A : Fin r → PSLAxis Γ, IsSimpleCut Γ A ∧ ∀ i, (A i).deck = b i := by
  have move (u : Deck Γ) (z : ℍ) : (u : PSL2) • z = (δ u : SL(2, ℝ)) • z := by
    rw [←lift_action (Deck Γ) l,l.equivalence.apply_symm_apply]
  have same (x y : ℍ) (hxy : Representation.projection Γ x = Representation.projection Γ y) :
      π x = π y := by
    obtain ⟨u,hu⟩ := (projection_eq_iff Γ x y).mp hxy
    exact (OrbitSurface.projection_eq_iff l.group x y).mpr ⟨δ u,(move u x).symm.trans hu⟩
  have hT (i) : 2 < |Matrix.trace (δ (b i) : SL(2, ℝ)).val| := by
    rw [←isAxial_mk_iff,show (QuotientGroup.mk (δ (b i) : SL(2, ℝ)) : PSL2) = _ from
      (l.projects (δ (b i))).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply (b i)))]
    exact h i
  let A (i : Fin r) : PSLAxis Γ := {
    deck := b i
    axis := hyperbolicAxis (δ (b i)) (hT i)
    isometry := isometry_hyperbolicAxis _ _
    period := translationLength (δ (b i))
    period_pos := translationLength_pos _ (hT i)
    translates := fun t => (move _ _).trans (hyperbolicAxis_translates _ (hT i) t)
    primitive := by
      intro a m hm he
      apply Loop.primitive (f i) (δ a) m hm (hT i)
      rw [←map_pow,he] }
  refine ⟨A,⟨?_,?_⟩,fun _ => rfl⟩
  · intro i s hs t ht he
    exact Loop.injective (f i) (hT i) hs ht (same _ _ he)
  intro i j hij
  have hne : ¬ ∃ c : l.group, δ (b j) = c*δ (b i)*c⁻¹ ∨ δ (b j) = c*(δ (b i))⁻¹*c⁻¹ := by
    rintro ⟨c,hc⟩
    apply hn i j hij
    exact ⟨l.equivalence c,by
      rcases hc with hb|hb
      · left
        simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg l.equivalence hb
      · right
        simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg l.equivalence hb⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact Set.disjoint_left.mp (Loop.disjoint (f i) (f j) (hT i) (hT j) (hd i j hij) hne)
    ⟨x,hx,rfl⟩ ⟨y,hy,same _ _ he⟩

end Trinion.Walk
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
