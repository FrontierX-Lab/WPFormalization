import Papers.WP.Proof.AlgebraicGeometry.ActualRationalChartRelation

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

/-- A pairwise overlap has one open projection and represents the actual relation. -/
structure Overlap (A B : Model n) where
  base : Scheme.{0}
  fst : base ⟶ A.base
  snd : base ⟶ B.base
  immersion : IsOpenImmersion fst
  same : Same A B fst snd
  factors : ∀ {X : Scheme.{0}} (a : X ⟶ A.base) (b : X ⟶ B.base),
    Same A B a b → ∃ t : X ⟶ base, t ≫ fst = a ∧ t ≫ snd = b

attribute [instance] Overlap.immersion

theorem OpenModel.overlap (h : OpenModel B) (A : Model n) : Nonempty (Overlap A B) := by
  obtain ⟨P, ⟨e⟩, hp⟩ := h A.ground A.family
  let x := P.hom ≫ pullback.fst A.ground B.ground
  let y := P.hom ≫ pullback.snd A.ground B.ground
  obtain ⟨hx, hy⟩ := (comparison_iff _ _ _ _ e x y).mpr
    ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  exact ⟨P.left, x, y, hp, ⟨hx, hy⟩, fun a b hs =>
    (comparison_iff _ _ _ _ e a b).mp ⟨hs.comm, hs.arrow⟩⟩

namespace Overlap

variable (P : Overlap A B) (Q : Overlap B A)

def swap : P.base ⟶ Q.base :=
  (Q.factors _ _ P.same.symm).choose

@[reassoc (attr := simp)]
theorem swap_fst : P.swap Q ≫ Q.fst = P.snd :=
  (Q.factors _ _ P.same.symm).choose_spec.1

@[reassoc (attr := simp)]
theorem swap_snd : P.swap Q ≫ Q.snd = P.fst :=
  (Q.factors _ _ P.same.symm).choose_spec.2

@[reassoc (attr := simp)]
theorem swap_swap : P.swap Q ≫ Q.swap P = 𝟙 P.base := by
  apply (cancel_mono P.fst).mp
  rw [Category.assoc, swap_fst, swap_snd, Category.id_comp]

theorem fst_iso (P : Overlap A A) : IsIso P.fst := by
  obtain ⟨t, ht, _⟩ := P.factors _ _ (Same.refl A (𝟙 _))
  exact ⟨t, (cancel_mono P.fst).mp (by rw [Category.assoc, ht, Category.comp_id,
    Category.id_comp]), ht⟩

theorem swap_id (P : Overlap A A) (h : OpenModel A) : P.swap P = 𝟙 _ := by
  apply (cancel_mono P.fst).mp
  rw [swap_fst, Category.id_comp]
  exact (h.unique _ _ P.same).symm

variable (R : Overlap A C) (U : Overlap B C)

private theorem third_same :
    Same B C (pullback.fst P.fst R.fst ≫ P.snd) (pullback.snd P.fst R.fst ≫ R.snd) := by
  have hs := P.same.symm.pre (pullback.fst P.fst R.fst)
  rw [pullback.condition] at hs
  exact hs.trans (R.same.pre _)

def third : pullback P.fst R.fst ⟶ U.base :=
  (U.factors _ _ (P.third_same R)).choose

@[reassoc (attr := simp)]
theorem third_fst : P.third R U ≫ U.fst = pullback.fst P.fst R.fst ≫ P.snd :=
  (U.factors _ _ (P.third_same R)).choose_spec.1

@[reassoc (attr := simp)]
theorem third_snd : P.third R U ≫ U.snd = pullback.snd P.fst R.fst ≫ R.snd :=
  (U.factors _ _ (P.third_same R)).choose_spec.2

def rotate : pullback P.fst R.fst ⟶ pullback U.fst Q.fst :=
  pullback.lift (P.third R U) (pullback.fst P.fst R.fst ≫ P.swap Q) (by simp)

@[reassoc (attr := simp)]
theorem rotate_fst : P.rotate Q R U ≫ pullback.fst U.fst Q.fst = P.third R U :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem rotate_snd : P.rotate Q R U ≫ pullback.snd U.fst Q.fst =
    pullback.fst P.fst R.fst ≫ P.swap Q :=
  pullback.lift_snd _ _ _

theorem rotate_three (V : Overlap C A) (W : Overlap C B) :
    P.rotate Q R U ≫ U.rotate W Q V ≫ V.rotate R W P = 𝟙 _ := by
  apply (cancel_mono (pullback.snd P.fst R.fst)).mp
  apply (cancel_mono R.fst).mp
  simp [pullback.condition]

end Overlap

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
