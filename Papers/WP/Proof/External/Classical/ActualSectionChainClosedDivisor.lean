import Papers.WP.Proof.External.Classical.ActualUnitTwistCoordinate

/-! Restriction to the zero scheme of a genuine Cartier section. -/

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


open WP.Geometry.SectionConormal

theorem closed_divisor_short (t : T ⟶ W) [IsClosedImmersion t] :
    (ShortComplex.mk (inclusion t) (WP.Geometry.SectionConormal.evaluation t)
      (inclusion_evaluation t)).ShortExact := by
  let A := SheafOfModules.toSheaf W.ringCatSheaf
  have he : Epi (WP.Geometry.SectionConormal.evaluation t) := by
    apply Functor.epi_of_epi_map A
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (A.map _)).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U s x hx
    obtain ⟨V, hv, hy, h⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := x) hx
    exact ⟨V, h, t.app_surjective V hv _, hy⟩
  exact { exact := ShortComplex.exact_kernel _ }

theorem section_chain_divisor (hp : HasUnitFrames P) (p : ι → (lineDual P ⟶ unit W))
    (i : ι) (t : T ⟶ W) [IsClosedImmersion t]
    (e : lineDual P ≅ ideal t) (he : e.hom ≫ inclusion t = p i)
    (hf : Module.Finite K (globalSpace q (unit W)))
    (h : (sectionSystem q hp p (directUnit t)).ChainCondition) :
    (sectionSystem q hp p (unit W)).ChainCondition := by
  let g := WP.Geometry.SectionConormal.evaluation t
  obtain ⟨w, hs⟩ := precompose_short _ _ _ (closed_divisor_short t) e he
  obtain ⟨z, hz⟩ := unit_twist_exact hp (p i) g w hs
  exact section_chain_step hp p g i z hz hf h

/-- The two-coordinate base case uses the original ideal and a unit frame
around its finite support. -/
theorem section_chain_two_coordinates (hp : HasUnitFrames P)
    (p : ι → (lineDual P ⟶ unit W)) (i j : ι) (C : SurfacePointCut q)
    (e : lineDual P ≅ ideal C.i) (he : e.hom ≫ inclusion C.i = p i)
    (d : (lineDual P).over U ≅ (unit W).over U) (hd : (p j).over U = d.hom)
    (hc : Set.range C.i ⊆ (U : Set W))
    (hf : Module.Finite K (globalSpace q (unit W))) :
    (sectionSystem q hp p (unit W)).ChainCondition := by
  let _ := C.closed
  exact section_chain_divisor hp p i C.i e he hf (section_chain_finite hp p C j d hd hc)

end GradedSections
end WP.NefFoundations
