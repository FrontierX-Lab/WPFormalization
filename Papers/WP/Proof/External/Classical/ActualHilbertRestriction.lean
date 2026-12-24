import Papers.WP.Proof.External.Classical.ActualClosedLineHilbertAdditivity

/-! Cartier restriction from Hilbert ranks of actual lines on closed subschemes. -/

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

namespace Tail

variable (J : Tail) {P : W.Modules} (h : HilbertBounds q P)
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

def table (q : W ⟶ Spec (CommRingCat.of K)) (P L M : W.Modules) (t : T ⟶ W) (b c : ℕ) : ℝ :=
  J.weight q P ((grid L M b c).obj (directUnit t))

include h hl hm

theorem restrict_ideal {U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T)
    [IsClosedImmersion t] [IsClosedImmersion i] (b c : ℕ)
    (hi : ClosedLine ((Scheme.Modules.pushforward t).obj (ideal i))) :
    J.table q P L M (i ≫ t) b c = J.table q P L M t b c -
      J.weight q P ((grid L M b c).obj ((Scheme.Modules.pushforward t).obj (ideal i))) := by
  have hs := image_sequence t (closed_ideal_sequence i)
  exact (J.iso q P ((grid L M b c).mapIso
      ((Scheme.Modules.pushforwardComp i t).app (unit U)).symm)).trans
    (J.add h (hi.mixed hl hm b c) ((direct_unit_closed t).mixed hl hm b c)
      (grid_sequence hl hm b c hs))

theorem table_empty (t : T ⟶ W) [IsClosedImmersion t] [IsEmpty T] :
    J.table q P L M t = 0 := by
  funext b c
  have hh := J.restrict_ideal h hl hm t (𝟙 T) b c
    (direct_ideal_closed t (hasUnitFrames_unit T) (empty_module_iso _ _))
  rw [Category.id_comp] at hh
  let e := (Scheme.Modules.pushforward t).mapIso (empty_module_iso (ideal (𝟙 T)) (unit T))
  exact hh.trans (sub_eq_zero.mpr (J.iso q P ((grid L M b c).mapIso e.symm)))

theorem table_left {U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T)
    [IsClosedImmersion t] [IsClosedImmersion i]
    (e : (Scheme.Modules.pullback t).obj L ≅ ideal i) :
    J.table q P L M (i ≫ t) = stepX (J.table q P L M t) := by
  funext b c
  obtain ⟨O, ho, _, ⟨u⟩⟩ := (hl.pullback t).affine_cover
  let a := e.symm ≪≫ lineDoubleDualIso _ O u ho
  let p := (Scheme.Modules.pushforward t).mapIso a ≪≫ (stepProjection t (unit T) hl).some.symm
  rw [J.restrict_ideal h hl hm t i b c (direct_ideal_closed t (hl.pullback t) e), stepX]
  exact congrArg (_ - ·) (J.iso q P ((grid L M b c).mapIso p ≪≫
    (grid_stepX L M (directUnit t) b c).some))

theorem table_right {U : Scheme.{0}} (t : T ⟶ W) (i : U ⟶ T)
    [IsClosedImmersion t] [IsClosedImmersion i]
    (e : (Scheme.Modules.pullback t).obj M ≅ ideal i) :
    J.table q P L M (i ≫ t) = stepY (J.table q P L M t) := by
  funext b c
  obtain ⟨O, ho, _, ⟨u⟩⟩ := (hm.pullback t).affine_cover
  let a := e.symm ≪≫ lineDoubleDualIso _ O u ho
  let p := (Scheme.Modules.pushforward t).mapIso a ≪≫ (stepProjection t (unit T) hm).some.symm
  rw [J.restrict_ideal h hl hm t i b c (direct_ideal_closed t (hm.pullback t) e), stepY]
  exact congrArg (_ - ·) (J.iso q P ((grid L M b c).mapIso p))

/-- One high twist direction suffices for all closed test schemes. -/
def mixed (h : HilbertBounds q P) (hl : HasUnitFrames L) (hm : HasUnitFrames M) :
    MixedEuler q L M where
  value t := J.table q P L M t
  length t _ _ := J.length h t
  trivial t _ _ := J.table_empty h hl hm t
  left t i _ _ _ e := J.table_left h hl hm t i e.some
  right t i _ _ _ e := J.table_right h hl hm t i e.some

end Tail
end Bivariate
end WP.NefFoundations
