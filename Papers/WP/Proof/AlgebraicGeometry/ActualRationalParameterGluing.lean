import Papers.WP.Proof.AlgebraicGeometry.ActualRationalChartOverlaps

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

variable {J : Type} (Y : J → Model n)

/-- Open gluing of the parameter schemes with exactly the prescribed overlap relation. -/
structure Parameters (Y : J → Model n) where
  base : Scheme.{0}
  toPoint : base ⟶ ground
  inc : ∀ j, (Y j).base ⟶ base
  openInc : ∀ j, IsOpenImmersion (inc j)
  comm : ∀ j, inc j ≫ toPoint = (Y j).ground
  cover : ∀ z : base, ∃ j y, inc j y = z
  exactOverlap : ∀ {T : Scheme.{0}} {i j : J} (a : T ⟶ (Y i).base) (b : T ⟶ (Y j).base),
    a ≫ inc i = b ≫ inc j ↔ Same (Y i) (Y j) a b

attribute [instance] Parameters.openInc

def data (h : ∀ i, OpenModel (Y i)) (P : ∀ i j, Overlap (Y i) (Y j)) :
    Scheme.GlueData where
  J := J
  U i := (Y i).base
  V ij := (P ij.1 ij.2).base
  f i j := (P i j).fst
  f_id i := (P i i).fst_iso
  f_open i j := (P i j).immersion
  t i j := (P i j).swap (P j i)
  t_id i := (P i i).swap_id (h i)
  t' i j k := (P i j).rotate (P j i) (P i k) (P j k)
  t_fac i j k := (P i j).rotate_snd (P j i) (P i k) (P j k)
  cocycle i j k := (P i j).rotate_three (P j i) (P i k) (P j k) (P k i) (P k j)

theorem parameters (h : ∀ i, OpenModel (Y i)) : Nonempty (Parameters Y) := by
  let P (i j : J) := (OpenModel.overlap (h j) (Y i)).some
  let D := data Y h P
  let p : ∀ i : D.J, D.U i ⟶ ground := fun i => (Y i).ground
  have hp (i j : D.J) : D.f i j ≫ p i = D.t i j ≫ D.f j i ≫ p j := by
    change (P i j).fst ≫ (Y i).ground = (P i j).swap (P j i) ≫ (P j i).fst ≫ (Y j).ground
    rw [Overlap.swap_fst_assoc]
    exact (P i j).same.comm
  refine ⟨D.glued, actualGlueData_groundMap D p hp, D.ι, D.ι_isOpenImmersion,
    actualGlueData_ι_groundMap D p hp, D.ι_jointly_surjective, ?_⟩
  intro V i j a b
  have hswap : D.t i j ≫ D.f j i = (P i j).snd := Overlap.swap_fst _ _
  constructor
  · intro hab
    let u := PullbackCone.IsLimit.lift (D.vPullbackConeIsLimit i j) a b hab
    have ha : u ≫ (P i j).fst = a :=
      PullbackCone.IsLimit.lift_fst (D.vPullbackConeIsLimit i j) a b hab
    have hb : u ≫ D.t i j ≫ D.f j i = b :=
      PullbackCone.IsLimit.lift_snd (D.vPullbackConeIsLimit i j) a b hab
    rw [hswap] at hb
    rw [← ha, ← hb]
    exact (P i j).same.pre u
  intro hab
  obtain ⟨u, hu, hv⟩ := (P i j).factors _ _ hab
  rw [← hu, ← hv, ← hswap, Category.assoc u, Category.assoc u]
  change u ≫ D.f i j ≫ D.ι i = u ≫ (D.t i j ≫ D.f j i) ≫ D.ι j
  rw [Category.assoc (D.t i j), D.glue_condition]

namespace Parameters

variable {Y} (P : Parameters Y)

def opens : P.base.OpenCover :=
  .mkOfCovers J (fun i => (Y i).base) P.inc P.cover P.openInc

theorem presented (h : ∀ i, LocallyOfFinitePresentation (Y i).ground) :
    LocallyOfFinitePresentation P.toPoint := by
  apply (IsZariskiLocalAtSource.iff_of_openCover
    (P := @LocallyOfFinitePresentation) P.opens).mpr
  intro i
  change LocallyOfFinitePresentation (P.inc i ≫ P.toPoint)
  rw [P.comm]
  exact h i

end Parameters

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
