import Papers.WP.Proof.AlgebraicGeometry.ActualStableRationalTwoComponentAtlas
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedZariskiStack
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroMonomorphicDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenAtlasGluing

/-! Scheme gluing for monomorphic open charts of the original rational stable stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)
abbrev Model (n : ℕ) := StableMarkedFamilyOver ground 0 n

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

/-- Equality of labelled families over the complex point, evaluated on arbitrary tests. -/
structure Same (A B : Model n) (a : T ⟶ A.base) (b : T ⟶ B.base) : Prop where
  comm : a ≫ A.ground = b ≫ B.ground
  arrow : Nonempty (cartesianStableFamily A.family a ⟶ cartesianStableFamily B.family b)

namespace Same

variable {a : T ⟶ A.base} {b : T ⟶ B.base} {c : T ⟶ C.base}

theorem refl (A : Model n) (a : T ⟶ A.base) : Same A A a a :=
  ⟨rfl, ⟨𝟙 _⟩⟩

theorem symm (h : Same A B a b) : Same B A b a :=
  ⟨h.comm.symm, h.arrow.map (fun f => inv f)⟩

theorem trans (h : Same A B a b) (k : Same B C b c) : Same A C a c :=
  ⟨h.comm.trans k.comm, ⟨h.arrow.some ≫ k.arrow.some⟩⟩

theorem pre (h : Same A B a b) (t : S ⟶ T) : Same A B (t ≫ a) (t ≫ b) :=
  ⟨by rw [Category.assoc, h.comm, Category.assoc],
    ⟨((cartesianStableFamilyComposition a t).app A.family).inv ≫
      (cartesianStableFamilyFunctor t).map h.arrow.some ≫
      ((cartesianStableFamilyComposition b t).app B.family).hom⟩⟩

end Same

/-- The original stable diagonal controls the parameter relation on tests. -/
theorem comparison_iff {X Y : Scheme.{0}} (p : X ⟶ ground) (q : Y ⟶ ground)
    (D : StableMarkedCurveFamily X 0 n) (E : StableMarkedCurveFamily Y 0 n)
    {P : Over (pullback p q)} (e : (actualStableChartComparison p q D E).obj.RepresentableBy P)
    (a : T ⟶ X) (b : T ⟶ Y) :
    (a ≫ p = b ≫ q ∧ Nonempty (cartesianStableFamily D a ⟶ cartesianStableFamily E b)) ↔
    ∃ k : T ⟶ P.left, k ≫ P.hom ≫ pullback.fst p q = a ∧
      k ≫ P.hom ≫ pullback.snd p q = b := by
  constructor
  · rintro ⟨h, ⟨u⟩⟩
    let w : Over.mk (pullback.lift a b h) ⟶ P :=
      e.homEquiv.symm ((actualStableChartPointEquiv p q D E a b h).symm u)
    have hw : w.left ≫ P.hom = pullback.lift a b h := Over.w w
    exact ⟨w.left, by rw [← Category.assoc, hw, pullback.lift_fst],
      by rw [← Category.assoc, hw, pullback.lift_snd]⟩
  rintro ⟨k, rfl, rfl⟩
  have h : (k ≫ P.hom ≫ pullback.fst p q) ≫ p = (k ≫ P.hom ≫ pullback.snd p q) ≫ q := by
    simp only [Category.assoc, pullback.condition]
  refine ⟨h, ⟨actualStableChartPointEquiv p q D E _ _ h (e.homEquiv (Over.homMk k ?_))⟩⟩
  change k ≫ P.hom = pullback.lift _ _ _
  apply pullback.hom_ext <;> simp

/-- An open chart, with the original comparison representing the open on each test. -/
def OpenModel (A : Model n) : Prop :=
  ∀ {T : Scheme.{0}} (q : T ⟶ ground) (D : StableMarkedCurveFamily T 0 n),
    ∃ P : Over (pullback q A.ground),
      Nonempty ((actualStableChartComparison q A.ground D A.family).obj.RepresentableBy P) ∧
      IsOpenImmersion (P.hom ≫ pullback.fst q A.ground)

/-- A family in a single open chart has a unique parameter, even over nonreduced schemes. -/
theorem OpenModel.unique (h : OpenModel A) (a b : T ⟶ A.base)
    (e : Same A A a b) : a = b := by
  obtain ⟨P, ⟨u⟩, hp⟩ := h A.ground A.family
  obtain ⟨k, hk, hl⟩ := (comparison_iff _ _ _ _ u a a).mp ⟨rfl, ⟨𝟙 _⟩⟩
  obtain ⟨k', hk', hl'⟩ := (comparison_iff _ _ _ _ u a b).mp ⟨e.comm, e.arrow⟩
  have hh := (cancel_mono (P.hom ≫ pullback.fst A.ground A.ground)).mp (hk.trans hk'.symm)
  rw [hh] at hl
  exact hl.symm.trans hl'

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
