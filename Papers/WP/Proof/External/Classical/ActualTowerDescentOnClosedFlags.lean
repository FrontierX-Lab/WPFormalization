import Papers.WP.Proof.External.Classical.ActualPushedTwistCoordinate

/-! Propagate the finite-coordinate ascending chain condition through
a hyperplane cut on a closed subscheme without new cohomology inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable (hp : HasUnitFrames P) (t : T ⟶ W) [IsClosedImmersion t]

def FiniteCoordinates (q : W ⟶ Spec (CommRingCat.of K))
    (hp : HasUnitFrames P) (G : W.Modules) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (p : ι → (lineDual P ⟶ unit W)),
    (sectionSystem q hp p G).ChainCondition

theorem FiniteCoordinates.enlarge {hp : HasUnitFrames P}
    (h : FiniteCoordinates q hp G) (s : lineDual P ⟶ unit W) :
    ∃ (ι : Type) (_ : Finite ι) (p : ι → (lineDual P ⟶ unit W)) (i : ι),
      p i = s ∧ (sectionSystem q hp p G).ChainCondition := by
  obtain ⟨ι, hi, p, h⟩ := h
  let r : Option ι → (lineDual P ⟶ unit W) := fun j => j.elim s p
  refine ⟨Option ι, inferInstance, r, none, rfl, ?_⟩
  intro D hd hs
  apply h D hd
  intro j n i v hv
  exact hs j n (some i) hv

theorem FiniteCoordinates.iso {hp : HasUnitFrames P}
    (h : FiniteCoordinates q hp G) (e : F ≅ G) : FiniteCoordinates q hp F := by
  obtain ⟨ι, hi, p, h⟩ := h
  exact ⟨ι, hi, p, section_chain_iso hp p e h⟩

include hp in
theorem pushed_short (s : lineDual P ⟶ unit W) {B : T.Modules} (g : unit T ⟶ B)
    (z : pullInverseSection t s ≫ g = 0)
    (hs : (ShortComplex.mk (pullInverseSection t s) g z).ShortExact) :
    ∃ w : mulSection s (directUnit t) ≫
      (lineStep P).map ((Scheme.Modules.pushforward t).map g) = 0,
      (ShortComplex.mk (mulSection s (directUnit t))
        ((lineStep P).map ((Scheme.Modules.pushforward t).map g)) w).ShortExact := by
  let S := ShortComplex.mk (pullInverseSection t s) g z
  let A := S.map (Scheme.Modules.pushforward t)
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hp.dual.affine_cover
  have h := twistMap_shortExact (lineDual P) O ho u A (image_shortExact t S hs)
  obtain ⟨e, he⟩ := pushed_twist_arrow t hp s
  exact precompose_short _ _ _ h e he

theorem finite_coordinates_cut [IsProper q] [IsIntegral T]
    {R : Scheme.{0}} (i : R ⟶ T) [IsClosedImmersion i]
    (s : lineDual P ⟶ unit W)
    (e : (Scheme.Modules.pullback t).obj (lineDual P) ≅ ideal i)
    (he : e.hom ≫ inclusion i = pullInverseSection t s)
    (h : FiniteCoordinates q hp (directUnit (i ≫ t))) :
    FiniteCoordinates q hp (directUnit t) := by
  obtain ⟨z, hs⟩ := precompose_short _ _ _ (closed_divisor_short i) e he
  let g := WP.Geometry.SectionConormal.evaluation i
  obtain ⟨w, hw⟩ := pushed_short hp t s g z hs
  have hF := h.iso ((Scheme.Modules.pushforwardComp i t).app (unit R))
  obtain ⟨ι, hi, p, j, hj, hc⟩ := hF.enlarge s
  subst s
  exact ⟨ι, hi, p, section_chain_step hp p ((Scheme.Modules.pushforward t).map g)
    j w hw (finite_twist_zero (t := t) (q := q) P) hc⟩

end GradedSections
end WP.NefFoundations
