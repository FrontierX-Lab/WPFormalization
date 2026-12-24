import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTransitionPoint

/-! For two fixed parameter values, comparisons in the finite scheme
and actual marked isomorphisms are in bijection, including automorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology WP.Geometry.SectionConormal Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y)

private theorem span_lift {B C W : Scheme.{0}} {p : B ⟶ ground} {q : C ⟶ ground}
    {F : StableMarkedCurveFamily B g n} {G : StableMarkedCurveFamily C g n}
    (D : MarkedChartSpan p q F G W) {s : Point B} {t : Point C} (w : Point W)
    (hl : w ≫ D.left = s) (hr : w ≫ D.right = t) :
    ∃ (a : cartesianStableFamily F s ⟶ cartesianStableFamily G t)
      (z : (cartesianStableFamily F s).prestable.curve ⟶ D.curve),
      z ≫ D.projection = (cartesianStableFamily F s).prestable.projection ≫ w ∧
      z ≫ D.toLeft = pullback.fst F.prestable.projection s ∧
      z ≫ D.toRight = a.iso.hom ≫ pullback.fst G.prestable.projection t := by
  subst s t
  let B' := D.reindex w
  let L := B'.leftCart.isoPullback
  let M := B'.rightCart.isoPullback
  refine ⟨B'.onCartesianFamilies, L.inv ≫ pullback.fst D.projection w, ?_, ?_, ?_⟩
  · apply (cancel_epi L.hom).mp
    rw [Category.assoc L.inv, Iso.hom_inv_id_assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun u => u ≫ w) B'.leftCart.isoPullback_hom_snd.symm
  · apply (cancel_epi L.hom).mp
    rw [Category.assoc L.inv, Iso.hom_inv_id_assoc]
    exact B'.leftCart.isoPullback_hom_fst.symm
  · change (L.inv ≫ pullback.fst D.projection w) ≫ D.toRight =
      (L.inv ≫ M.hom) ≫ pullback.fst _ _
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun u => L.inv ≫ u) B'.rightCart.isoPullback_hom_fst.symm

theorem exists_iso_of_point {w : Point (R i j).W}
    (hl : w ≫ (R i j).span.left = (P i).coordinates.point x)
    (hr : w ≫ (R i j).span.right = (P j).coordinates.point y) :
    ∃ a : P.curve i x ⟶ P.curve j y, (P.comparisonOfIso hx hy a).Factors (R i j).span w := by
  obtain ⟨e, z, hz, hl', hr'⟩ := span_lift _ w hl hr
  exact ⟨e, hl, hr, z, hz, hl', hr'⟩

theorem unique_iso_of_point {w : Point (R i j).W} {a b : P.curve i x ⟶ P.curve j y}
    (ha : (P.comparisonOfIso hx hy a).Factors (R i j).span w)
    (hb : (P.comparisonOfIso hx hy b).Factors (R i j).span w) : a = b := by
  obtain ⟨_, _, z, hz, hl, hr⟩ := ha
  obtain ⟨_, _, z', hz', hl', hr'⟩ := hb
  have he : z = z' :=
    (R i j).span.leftCart.hom_ext (hl.trans hl'.symm) (hz.trans hz'.symm)
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply pullback.hom_ext
  · exact hr.symm.trans ((congrArg (fun u => u ≫ (R i j).span.toRight) he).trans hr')
  · exact a.hom_over.trans b.hom_over.symm

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
