import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainRecovery

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable {C D : Physical.Object g n} {m : ℕ}
attribute [local instance] PlainPiece.smooth

namespace PlainSplit
variable (A : PlainSplit C m)


variable {Z : Physical.Object g n}

variable (B : PlainSplit D m)

local notation "J₀" => Fin (m + 1)

theorem match_one (e : Plain C ≃ Plain D) (he : MapsPlots e) (hf : MapsPlots e.symm)
    (j : J₀) (hj : A.imageIndex B e j = j)
    (hg : (A.piece j).genus = (B.piece j).genus)
    (hn : (A.piece j).marks = (B.piece j).marks) :
    ∃ u : (A.piece j).model.prestable.curve ≅ (B.piece j).model.prestable.curve,
      u.hom ≫ (B.piece j).model.prestable.projection = (A.piece j).model.prestable.projection ∧
      ∀ t, ∃ s, (A.piece j).model.prestable.marks s ≫ u.hom =
        (B.piece j).model.prestable.marks t := by
  obtain ⟨E,hE,_⟩ := A.pieces_match B e he hf j j hj
  obtain ⟨u,hu,hu'⟩ :=
    arbitrary_iso (A.piece j).stable (B.piece j).stable hg hn E hE
  refine ⟨u,hu,fun t => ?_⟩
  let p := marked (B.piece j).stable (C := (B.piece j).model) t
  have hi : u.inv ≫ (A.piece j).model.prestable.projection =
        (B.piece j).model.prestable.projection := by
    rw [← hu,u.inv_hom_id_assoc]
  let x : Surface (A.piece j).stable (A.piece j).model :=
    ⟨p.point ≫ u.inv,by rw [Category.assoc,hi,p.ground]⟩
  have hx : x.point ≫ u.hom = p.point := by
    change (p.point ≫ u.inv) ≫ u.hom = _
    rw [Category.assoc,u.inv_hom_id,Category.comp_id]
  have hm : x ∈ Set.range (marked (A.piece j).stable) := by
    by_contra h
    let y : (A.piece j).Core := ⟨x,h⟩
    exact (E y).property ⟨t,Surface.ext (hx.symm.trans (hu' y))⟩
  obtain ⟨s,hs⟩ := hm
  exact ⟨s,by rw [← hs] at hx; exact hx⟩

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
