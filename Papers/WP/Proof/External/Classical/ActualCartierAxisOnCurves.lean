import Papers.WP.Proof.External.Classical.ActualCartierPowersOnEmptyCuts

/-! Move one representative off the other on a curve. All powers of
degree at least two vanish, even without a chosen class for the unit. -/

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


open Filter
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {x : B} {J : CartierPairing B q}
    {L : W.Modules} {t : T ⟶ W} {R S : Scheme.{0}} {d : ℕ}

theorem curve_power_zero [IsProper q] [Infinite K] [IsIntegral T] [IsClosedImmersion t]
    (hx : J.represents L x) (hl : HasSectionCover L)
    (d : topologicalKrullDim T ≤ 1) (m : ℕ) : J.integral t (x ^ (m + 2)) = 0 := by
  let p := genericPoint ↥T
  have hf := hl.pullback t
  obtain ⟨R, a, ca, ⟨da⟩, hp⟩ :=
    exists_divisor_off_point (q := t ≫ q) hf.frames hf.generated p
  let V : T.Opens := ⟨(Set.range a)ᶜ, a.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨S, b, cb, ⟨db⟩, _, hv⟩ :=
    exists_moving_divisor_in_chart (q := t ≫ q) hf.frames hf.generated (𝟙 T) d V p hp
  have hd : Disjoint (Set.range a) (Set.range b) := by
    apply Set.disjoint_left.mpr
    intro u hu hu'
    exact (hv ⟨⟨u, rfl⟩, hu'⟩) hu
  have ha := hf.frames.ideal_equations da
  have hb := hf.frames.ideal_equations db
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
  let e : (Scheme.Modules.pullback (a ≫ t)).obj L ≅ ideal u :=
    ((Scheme.Modules.pullbackComp a t).app L).symm ≪≫
      (Scheme.Modules.pullback a).mapIso db ≪≫
      asIso (WP.Geometry.SectionConormal.Comparison.beta b u a v hw)
  rw [pow_succ', pow_succ', ← hx t a ha ⟨da⟩, ← hx (a ≫ t) u hu ⟨e⟩]
  exact empty_power hx _ m


end GradedSections
end WP.NefFoundations
