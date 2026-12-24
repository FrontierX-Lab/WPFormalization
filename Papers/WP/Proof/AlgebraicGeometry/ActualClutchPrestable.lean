import Papers.WP.Proof.AlgebraicGeometry.ActualClutchNative
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveDimension

/-! A rational attachment of two prestable field fibres has the sum of their genera. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

theorem connected {g d : ℕ} (p : X ⟶ k) (q : Y ⟶ k) (a : k ⟶ X) (b : k ⟶ Y)
    (i : X ⟶ Z) (j : Y ⟶ Z) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hp : PrestableFieldFibre p g) (hq : PrestableFieldFibre q d) : ConnectedSpace ↥Z := by
  let : Nonempty ↥X := ⟨a o⟩
  let : Nonempty ↥Y := ⟨b o⟩
  let : ConnectedSpace ↥X :=
    actualFieldScheme_connected_of_groundConstants_surjective p hp.constants.surjective
  let : ConnectedSpace ↥Y :=
    actualFieldScheme_connected_of_groundConstants_surjective q hq.constants.surjective
  apply connectedSpace_iff_univ.mpr
  rw [← hc]
  exact _root_.IsConnected.union ⟨i (a o), ⟨a o, rfl⟩, ⟨b o, congrArg (fun m => m o) h.w.symm⟩⟩
    (isConnected_range i.continuous) (isConnected_range j.continuous)

/-- The original reduced proper union is a prestable field fibre, with native H¹,
its true geometric dimension and the scalar global sections. -/
theorem fibre [IsReduced Z] {g d : ℕ} (p : X ⟶ k) (q : Y ⟶ k) (r : Z ⟶ k) [IsProper r]
    (a : k ⟶ X) (b : k ⟶ Y) (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (sa : SmoothSectionNeighbourhood p a) (sb : SmoothSectionNeighbourhood q b)
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = p) (hj : j ≫ r = q) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hp : PrestableFieldFibre p g) (hq : PrestableFieldFibre q d) :
    PrestableFieldFibre r (g + d) := by
  let : ConnectedSpace ↥Z := connected p q a b i j h hc hp hq
  have hn := atWorstNodal p q r a b ha hb sa sb i j hi hj h hc hp.nodal hq.nodal
  have hd : topologicalKrullDim Z = 1 :=
    (actualNodalCurve_dimensionLeOne r hn).antisymm
      (hp.dimension.symm.le.trans i.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le)
  have h₀ := actualProperReducedConnected_constants r (a ≫ i) (by rw [Category.assoc, hi, ha])
  obtain ⟨hf, hg⟩ := native p q r a b ha i j hi hj h hc hp hq
  exact ⟨inferInstance, hd, h₀, hf, hg, hn⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch
