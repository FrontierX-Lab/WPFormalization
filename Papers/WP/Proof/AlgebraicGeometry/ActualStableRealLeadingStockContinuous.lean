import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockStill

/-! Continuity of physical restriction on an arbitrary marked slice. -/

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
namespace Trinion.Stock

theorem descend {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {q : X → Y} (h : IsOpenQuotientMap q) (s : Set Y) (f : s → Z)
    (hf : Continuous (fun p : q ⁻¹' s => f ⟨q p.val,p.property⟩)) : Continuous f := by
  rw [continuous_def]
  intro t ht
  obtain ⟨u,hu,he⟩ := isOpen_induced_iff.mp (hf.isOpen_preimage t ht)
  refine isOpen_induced_iff.mpr ⟨q '' u,h.isOpenMap u hu,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,hxy⟩
    have hxs : q x ∈ s := hxy.symm ▸ y.property
    have hh : (⟨x,hxs⟩ : q ⁻¹' s) ∈ Subtype.val ⁻¹' u := hx
    rw [he] at hh
    exact (show (⟨q x,hxs⟩ : s) = y from Subtype.ext hxy) ▸
      (show (⟨q x,hxs⟩ : s) ∈ f ⁻¹' t from hh)
  · intro hy
    obtain ⟨x,hx⟩ := h.surjective y.val
    have hxs : q x ∈ s := hx.symm ▸ y.property
    refine ⟨x,?_,hx⟩
    change (⟨x,hxs⟩ : q ⁻¹' s) ∈ Subtype.val ⁻¹' u
    rw [he]
    change f ⟨q x,hxs⟩ ∈ t
    rw [show (⟨q x,hxs⟩ : s) = y from Subtype.ext hx]
    exact hy

open BorderedWP (toMarkedClass)

theorem continuous_slice {S Z : Fixed} (J : Deck Z.Source.val →* Deck S.Source.val)
    (s : Set S.X) (p : ∀ ρ : S.Reps, toMarkedClass ρ ∈ s → Z.Reps)
    (hp : ∀ ρ h, (p ρ h).val = restrictMarkedHolonomy J ρ.val) :
    ∃ f : s → Z.X, Continuous f ∧ ∀ ρ h, f ⟨toMarkedClass ρ,h⟩ = toMarkedClass (p ρ h) := by
  have hq : IsOpenQuotientMap (toMarkedClass : S.Reps → S.X) :=
    original_mixed_marked_projection_isOpenQuotientMap
  choose a ha using hq.surjective
  let f : s → Z.X := fun y => toMarkedClass (p (a y.val) (by rw [ha]; exact y.property))
  have he (ρ : S.Reps) (h : toMarkedClass ρ ∈ s) :
      f ⟨toMarkedClass ρ,h⟩ = toMarkedClass (p ρ h) := by
    apply Quot.sound
    dsimp only
    rw [hp,hp]
    exact restrictMarkedHolonomy_conjugate J
      (actual_mixed_marked_conjugate_of_class_eq _ _ (ha (toMarkedClass ρ)))
  refine ⟨f,descend hq s f ?_,he⟩
  simp only [he]
  have hc : Continuous (fun y : (toMarkedClass : S.Reps → S.X) ⁻¹' s =>
      p y.val y.property) := by
    apply continuous_induced_rng.mpr
    simp only [comp_def,hp]
    exact (continuous_restrictMarkedHolonomy J).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hq' : IsOpenQuotientMap (toMarkedClass : Z.Reps → Z.X) :=
    original_mixed_marked_projection_isOpenQuotientMap
  exact hq'.continuous.comp hc

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
