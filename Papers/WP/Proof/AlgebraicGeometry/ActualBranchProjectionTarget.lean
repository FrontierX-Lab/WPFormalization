import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionClean

/-! Centred finite target charts at every closed point of the special target fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}

local notation "k" => ResidueField R
local notation "ι" => Spec.map (CommRingCat.ofHom (residue R))
local notation "V" => Spec (CommRingCat.of R)

variable [Algebra ℂ R] [IsAlgClosed (ResidueField R)]

theorem target_disc (E : StableMarkedCurveFamily (V) g n)
    (hc : Charts E.prestable.projection)
    (z : ↥(pullback E.prestable.projection (ι))) (hz : IsClosed {z}) :
    let x := pullback.fst E.prestable.projection (ι) z
    (∃ D : Disc E.prestable.projection x (lineCoordinate R),
      ∀ i t, D.inc t ∈ Set.range (E.prestable.marks i) →
        algebraMap R[X] (Localization.Away D.s) X ∈ t.asIdeal) ∨
    (∃ (d : R) (D : Disc E.prestable.projection x (quadraticCoordinate d)), d ≠ 0 ∧
      d ∈ maximalIdeal R ∧
      (∀ i, Disjoint (Set.range D.inc) (Set.range (E.prestable.marks i))) ∧
      nodeX d ∈ (Spec.algebraMap _ _ D.point).asIdeal ∧
      nodeY d ∈ (Spec.algebraMap _ _ D.point).asIdeal) := by
  let F := E.prestable
  let x := pullback.fst F.projection (ι) z
  let q := pullback.snd F.projection (ι)
  have : IsProper F.projection := F.proper
  have hx : F.projection x = closedPoint R := by
    change (pullback.fst _ _ ≫ F.projection) z = _
    rw [pullback.condition, Scheme.Hom.comp_apply,
      Subsingleton.elim (q z) (closedPoint (k))]
    exact comap_closedPoint (residue R)
  rcases window_cases hc x with hW | ⟨d, W, hd, h₁, h₂⟩
  · obtain ⟨W⟩ := hW
    let v := pointOfClosedPoint q z hz
    left
    apply line_disc F hx W (v ≫ pullback.fst F.projection (ι))
    · rw [Category.assoc, pullback.condition, ← Category.assoc,
        show v ≫ q = 𝟙 _ from pointOfClosedPoint_comp _ _ _, Category.id_comp]
    · rw [Scheme.Hom.comp_apply, show v (closedPoint (k)) = z from
        pointOfClosedPoint_apply _ _ _ _]
  right
  obtain ⟨D, hD⟩ := node_disc E hx W h₁ h₂
  refine ⟨d, D, hd, ?_, hD⟩
  change d ∈ (closedPoint R).asIdeal
  rw [← hx, ← W.centre_base]
  change algebraMap R (NodeRing R d) d ∈ W.centre.asIdeal
  rw [← node_product]
  exact W.centre.asIdeal.mul_mem_right _ h₁

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
