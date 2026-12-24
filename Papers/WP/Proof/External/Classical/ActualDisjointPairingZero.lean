import Papers.WP.Proof.External.Classical.ActualPencilFlagAtTwoCurves
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedIdealUnitOffSupport

/-! Two disjoint Cartier representatives annihilate every further mixed pairing. -/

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


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {J : CartierPairing A q} {x y : A}
    {T R S : Scheme.{0}} {t : T ⟶ W}

/-- The empty effective divisor satisfies the regular equation one. -/
theorem cartier_empty (v : R ⟶ T) [IsEmpty R] : CartierEquations v := by
  intro z
  obtain ⟨U, hu, hz, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  refine ⟨⟨U, hu⟩, 1, hz, ?_, ?_⟩
  · rw [Scheme.ker_eq_top_of_isEmpty, Ideal.span_singleton_one]
    rfl
  · intro a ha
    exact (mul_one a).symm.trans ha

variable [IsClosedImmersion t]

/-- Restrict the second equation to the first divisor, then compare with
the unit line on the very same empty intersection. -/
theorem CartierPairing.disjoint_zero (hx : J.represents L x) (hy : J.represents M y)
    (ho : J.represents (SheafOfModules.unit W.ringCatSheaf) 0)
    (a : R ⟶ T) (b : S ⟶ T) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : CartierEquations a) (hb : CartierEquations b)
    (da : (Scheme.Modules.pullback t).obj L ≅ ideal a)
    (db : (Scheme.Modules.pullback t).obj M ≅ ideal b)
    (hd : Disjoint (Set.range a) (Set.range b)) (z : A) :
    J.integral t (x * y * z) = 0 := by
  let u := pullback.fst a b
  let v := pullback.snd a b
  have hw : u ≫ a = v ≫ b := pullback.condition
  let _ : IsEmpty ↥(pullback a b : Scheme.{0}) := ⟨fun p => by
    have hp : a (u p) ∈ Set.range b :=
      ⟨v p, by rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]⟩
    exact Set.disjoint_left.mp hd ⟨u p, rfl⟩ hp⟩
  have hu := cartier_empty u
  have hk : u.ker = b.ker.comap a := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion b a
  let _ := cartierBeta_isIso_of_regular_local_equations b u a v hw hk hb hu
  let e : (Scheme.Modules.pullback (a ≫ t)).obj M ≅ ideal u :=
    ((Scheme.Modules.pullbackComp a t).app M).symm ≪≫
      (Scheme.Modules.pullback a).mapIso db ≪≫
      asIso (WP.Geometry.SectionConormal.Comparison.beta b u a v hw)
  let f := unitPullbackIso (a ≫ t) ≪≫ (actualClosedIdeal_unit_of_empty u).symm
  rw [mul_assoc, ← hx t a ha ⟨da⟩, ← hy (a ≫ t) u hu ⟨e⟩,
    ho (a ≫ t) u hu ⟨f⟩, zero_mul, map_zero]

/-- Any system of inverse line classes has the required trivial-line normalization. -/
theorem InverseLineClasses.represents_zero (C : InverseLineClasses J) :
    J.represents (SheafOfModules.unit W.ringCatSheaf) 0 := by
  rw [← C.trivial]
  exact C.restrict (hasUnitFrames_unit W)

end WP.NefFoundations
