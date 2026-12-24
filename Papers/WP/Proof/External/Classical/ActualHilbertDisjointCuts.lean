import Papers.WP.Proof.External.Classical.ActualAcyclicTwistFlag

/-! A disjoint second section makes a whole direction of the rank table constant. -/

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

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {t : T ⟶ W} {R : Scheme.{0}} {n : ℕ}


theorem right_zero (q : W ⟶ Spec (CommRingCat.of K)) (P L : W.Modules)
    (hm : HasUnitFrames M) (n : ℕ) (e : (Scheme.Modules.pullback t).obj M ≅ unit T) :
    stepY (flagRanks q P L M t n) = 0 := by
  obtain ⟨O, ho, _, ⟨u⟩⟩ := (hm.pullback t).affine_cover
  let a := e.symm ≪≫ lineDoubleDualIso _ O u ho
  let p := (Scheme.Modules.pushforward t).mapIso a ≪≫ (stepProjection t (unit T) hm).some.symm
  funext b c
  exact sub_eq_zero.mpr (congrFun (hilbert_iso q P ((grid L M b c).mapIso p)) n)

private theorem disjoint_trivial {S : Scheme.{0}} (a : R ⟶ T) (b : S ⟶ T)
    [IsClosedImmersion a] [IsClosedImmersion b] (hb : CartierEquations b)
    (db : (Scheme.Modules.pullback t).obj M ≅ ideal b)
    (hd : Disjoint (Set.range a) (Set.range b)) :
    Nonempty ((Scheme.Modules.pullback (a ≫ t)).obj M ≅ unit R) := by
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
  exact ⟨((Scheme.Modules.pullbackComp a t).app M).symm ≪≫
    (Scheme.Modules.pullback a).mapIso db ≪≫
    asIso (WP.Geometry.SectionConormal.Comparison.beta b u a v hw) ≪≫
    actualClosedIdeal_unit_of_empty u⟩

variable [IsClosedImmersion t] [IsIntegral T] [Infinite K] [IsProper q]

theorem Window.above_curve (h : Window q P L M t n d) (hp : HasUnitFrames P)
    (hl : HasSectionCover L) (hm : HasSectionCover M) {x y : ℕ} (hxy : x + y + 2 ≤ d)
    (hn : diff (flagRanks q P L M t n) (x + 1) (y + 1) ≠ 0) :
    1 < topologicalKrullDim T := by
  by_contra! hd
  let p := genericPoint ↥T
  have hf := hl.pullback t
  have hg := hm.pullback t
  obtain ⟨R, a, ha, ⟨da⟩, hp'⟩ :=
    exists_divisor_off_point (q := t ≫ q) hf.frames hf.generated p
  let V : T.Opens := ⟨(Set.range a)ᶜ, a.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨S, b, hb, ⟨db⟩, _, hv⟩ :=
    exists_moving_divisor_in_chart (q := t ≫ q) hg.frames hg.generated (𝟙 T) hd V p hp'
  have hdis : Disjoint (Set.range a) (Set.range b) := by
    apply Set.disjoint_left.mpr
    intro u hu hu'
    exact (hv ⟨⟨u, rfl⟩, hu'⟩) hu
  obtain ⟨e⟩ := disjoint_trivial a b (hg.frames.ideal_equations db) db hdis
  have hz := right_zero q P L hm.frames n e
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, d = l + 1 := ⟨d - 1, by omega⟩
  have hr := (h.left hp hl.frames hm.frames da).2 x (y + 1) (by omega)
  apply hn
  rw [← hr, ← diff_stepY, hz, diff_zero]

end Bivariate
end WP.NefFoundations
