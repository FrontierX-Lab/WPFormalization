import Papers.WP.Proof.AlgebraicGeometry.ActualRationalParameterGluing

/-! Scheme gluing for monomorphic open charts of the original rational stable stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

variable {J : Type} {Y : J → Model n}

namespace Parameters

variable (P : Parameters Y)

/-- Rigidity of the marked rational curves supplies the full cocycle on the actual
family groupoid, on all test objects of the big Zariski site. -/
def descent (hn : 3 ≤ n) : (stableMarkedFamilyPseudofunctor 0 n).DescentData P.opens.f where
  obj i := (Y i).family
  hom := by
    intro V q i j a b ha hb
    exact ((P.exactOverlap (i := i) (j := j) a b).mp (ha.trans hb.symm)).arrow.some
  pullHom_hom := by
    intro V W g q r e i j a b ha hb ga gb hga hgb
    exact (actualStableGenusZero_subsingleton
      (cartesianStableFamily (Y i).family ga) (cartesianStableFamily (Y j).family gb)
      (r ≫ P.toPoint) hn).elim _ _
  hom_self := by
    intro V q i a ha
    exact (actualStableGenusZero_subsingleton
      (cartesianStableFamily (Y i).family a) (cartesianStableFamily (Y i).family a)
      (q ≫ P.toPoint) hn).elim _ _
  hom_comp := by
    intro V q i j k a b c ha hb hc
    exact (actualStableGenusZero_subsingleton
      (cartesianStableFamily (Y i).family a) (cartesianStableFamily (Y k).family c)
      (q ≫ P.toPoint) hn).elim _ _

end Parameters

/-- A union of open charts with a global family recovered on the charts. -/
structure Union (Y : J → Model n) (A : Model n) where
  inc : ∀ i, (Y i).base ⟶ A.base
  openInc : ∀ i, IsOpenImmersion (inc i)
  cover : ∀ z : A.base, ∃ i y, inc i y = z
  restrict : ∀ i, Same (Y i) A (𝟙 _) (inc i)
  exactOverlap : ∀ {T : Scheme.{0}} {i j : J} (a : T ⟶ (Y i).base) (b : T ⟶ (Y j).base),
    a ≫ inc i = b ≫ inc j ↔ Same (Y i) (Y j) a b

attribute [instance] Union.openInc

theorem union_exists (hn : 3 ≤ n) (h : ∀ i, OpenModel (Y i))
    (hfp : ∀ i, LocallyOfFinitePresentation (Y i).ground) :
    ∃ A : Model n, LocallyOfFinitePresentation A.ground ∧ Nonempty (Union Y A) := by
  obtain ⟨P⟩ := parameters Y h
  have hp := P.presented hfp
  let D := P.descent hn
  let A : Model n := ⟨P.base, LocallyOfFiniteType.isLocallyNoetherian P.toPoint,
    P.toPoint, zariskiDescentStableMarkedFamily P.opens D⟩
  refine ⟨A, hp, ⟨P.inc, P.openInc, P.cover, ?_, P.exactOverlap⟩⟩
  intro i
  exact ⟨(Category.id_comp _).trans (P.comm i).symm,
    ⟨(cartesianStableFamilyIdentity.app (Y i).family).hom ≫
      (zariskiDescentStableMarkedFamilyIso P.opens D i).hom⟩⟩

namespace Union

variable (U : Union Y A)

def opens : A.base.OpenCover :=
  .mkOfCovers J (fun i => (Y i).base) U.inc U.cover U.openInc

theorem lift (i : J) (a : T ⟶ (Y i).base) : Same (Y i) A a (a ≫ U.inc i) := by
  have e := (U.restrict i).pre a
  rwa [Category.comp_id] at e

theorem left (i : J) (a : T ⟶ (Y i).base) (b : T ⟶ A.base)
    (e : Same (Y i) A a b) : a ≫ U.inc i = b := by
  apply Scheme.Cover.hom_ext (U.opens.pullback₁ b)
  intro j
  let x := pullback.fst b (U.inc j)
  let y := pullback.snd b (U.inc j)
  have hy : x ≫ b = y ≫ U.inc j := pullback.condition
  have hh := e.pre x
  rw [hy] at hh
  change x ≫ a ≫ U.inc i = x ≫ b
  rw [hy, ← Category.assoc]
  exact (U.exactOverlap _ _).mpr (hh.trans (U.lift j y).symm)

include U in
theorem unique (a b : T ⟶ A.base) (e : Same A A a b) : a = b := by
  apply Scheme.Cover.hom_ext (U.opens.pullback₁ a)
  intro i
  let x := pullback.fst a (U.inc i)
  let y := pullback.snd a (U.inc i)
  have hy : x ≫ a = y ≫ U.inc i := pullback.condition
  have hh := e.pre x
  rw [hy] at hh
  change x ≫ a = x ≫ b
  rw [hy]
  exact U.left i y _ ((U.lift i y).trans hh)

end Union

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
