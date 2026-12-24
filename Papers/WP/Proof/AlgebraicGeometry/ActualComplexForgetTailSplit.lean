import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailInsert

/-! A decomposition with fixed source family pulls back on every scheme-valued fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open SepTree.Cutting

variable {F : StableMarkedCurveFamily S g n} {D : StableMarkedCurveFamily S 0 3}
    {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n}

structure Split (F : StableMarkedCurveFamily S g n) (t : Fin n)
    (D : StableMarkedCurveFamily S 0 3) (G : StableMarkedCurveFamily S g (n + 1)) where
  i : F.prestable.curve ⟶ G.prestable.curve
  j : D.prestable.curve ⟶ G.prestable.curve
  hi : i ≫ G.prestable.projection = F.prestable.projection
  hj : j ≫ G.prestable.projection = D.prestable.projection
  first : IsClosedImmersion i
  second : IsClosedImmersion j
  meet : IsPullback (F.prestable.marks t) (D.prestable.marks 2) i j
  cover : Set.range i ∪ Set.range j = Set.univ
  fresh : G.prestable.marks 0 = D.prestable.marks 0 ≫ j
  here : G.prestable.marks t.succ = D.prestable.marks 1 ≫ j
  away : ∀ s : Fin n, s ≠ t → G.prestable.marks s.succ = F.prestable.marks s ≫ i

attribute [instance] Split.first Split.second

def Insert.split (B : Insert F t D) : Split F t D B.family :=
  ⟨B.i,B.j,B.hi,B.hj,B.first,B.second,B.meet,B.cover,B.fresh,B.here,B.away⟩

theorem fibre_mark {l h : ℕ} {F : StableMarkedCurveFamily S g n}
    {G : StableMarkedCurveFamily S h l} {p : Fin n} {q : Fin l}
    {i : F.prestable.curve ⟶ G.prestable.curve}
    (hi : i ≫ G.prestable.projection = F.prestable.projection)
    (he : G.prestable.marks q = F.prestable.marks p ≫ i) (x : B ⟶ S) :
    (cartesianStableFamily G x).prestable.marks q =
      (cartesianStableFamily F x).prestable.marks p ≫ fibreMap x i hi := by
  apply pullback.hom_ext
  · rw [Category.assoc,fibreMap_fst,← Category.assoc]
    exact (cartesianMarks_fst _ _ _ G.prestable.section_eq q).trans
      ((congrArg (x ≫ ·) he).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ i) (cartesianMarks_fst _ _ _ F.prestable.section_eq p).symm)))
  rw [Category.assoc,fibreMap_snd]
  exact ((cartesianStableFamily G x).prestable.section_eq q).trans
    ((cartesianStableFamily F x).prestable.section_eq p).symm

def Split.pull (H : Split F t D G) {K : Type} [Field K] (x : pt K ⟶ S) :
    Split (cartesianStableFamily F x) t (cartesianStableFamily D x)
      (cartesianStableFamily G x) where
  i := fibreMap x H.i H.hi
  j := fibreMap x H.j H.hj
  hi := fibreMap_snd x H.i H.hi
  hj := fibreMap_snd x H.j H.hj
  first := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (fibreMap_pullback x H.i H.hi).flip H.first
  second := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (fibreMap_pullback x H.j H.hj).flip H.second
  meet := by
    have he : fibreMarks F.prestable x t ≫ fibreMap x H.i H.hi =
        fibreMarks D.prestable x 2 ≫ fibreMap x H.j H.hj := by
      apply pullback.hom_ext
      · rw [Category.assoc,Category.assoc,fibreMap_fst,fibreMap_fst,
          first_projection_assoc,first_projection_assoc,H.meet.w]
      rw [Category.assoc,Category.assoc,fibreMap_snd,fibreMap_snd,
        second_projection,second_projection]
    apply IsPullback.of_bot _ he (fibreMap_pullback x H.j H.hj)
    rw [first_projection,fibreMap_fst]
    exact (fibreMarks_pullback F.prestable x _).paste_vert H.meet
  cover := by
    apply Set.eq_univ_of_forall
    intro z
    exact (H.cover.symm.le (Set.mem_univ (pullback.fst G.prestable.projection x z))).imp
      (fibreMap_mem_range x H.i H.hi z) (fibreMap_mem_range x H.j H.hj z)
  fresh := fibre_mark H.hj H.fresh x
  here := fibre_mark H.hj H.here x
  away s h := fibre_mark H.hi (H.away s h) x

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
