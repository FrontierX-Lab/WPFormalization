import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingJoin

/-! Clutching respects Cartesian maps on both variable components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

structure Cartesian (f : S ⟶ T) (X : StableMarkedCurveFamily S g n)
    (Y : StableMarkedCurveFamily T g n) where
  total : X.prestable.curve ⟶ Y.prestable.curve
  square : IsPullback total X.prestable.projection Y.prestable.projection f
  marks : ∀ t, X.prestable.marks t ≫ total = f ≫ Y.prestable.marks t

namespace Cartesian

variable {f : S ⟶ T} {q : T ⟶ U} {X : StableMarkedCurveFamily S g n}
    {Y : StableMarkedCurveFamily T g n} {Z : StableMarkedCurveFamily U g n}

@[ext]
theorem ext {u v : Cartesian f X Y} (he : u.total = v.total) : u = v := by
  cases u
  cases v
  simp_all

def comp (u : Cartesian f X Y) (v : Cartesian q Y Z) : Cartesian (f ≫ q) X Z where
  total := u.total ≫ v.total
  square := u.square.paste_horiz v.square
  marks t := by rw [← Category.assoc,u.marks,Category.assoc,v.marks,Category.assoc]

def id (X : StableMarkedCurveFamily S g n) : Cartesian (𝟙 S) X X where
  total := 𝟙 _
  square := IsPullback.of_horiz_isIso ⟨by simp⟩
  marks t := by simp

def pull (Y : StableMarkedCurveFamily T g n) (f : S ⟶ T) :
    Cartesian f (cartesianStableFamily Y f) Y where
  total := pullback.fst _ _
  square := IsPullback.of_hasPullback _ _
  marks := cartesianMarks_fst _ _ _ Y.prestable.section_eq

def compare (u : Cartesian f X Y) : X ⟶ cartesianStableFamily Y f where
  iso := u.square.isoPullback
  hom_over := u.square.isoPullback_hom_snd
  marks t := by
    apply pullback.hom_ext
    · rw [Category.assoc,u.square.isoPullback_hom_fst,u.marks]
      exact (cartesianMarks_fst _ _ _ Y.prestable.section_eq t).symm
    rw [Category.assoc,u.square.isoPullback_hom_snd,X.prestable.section_eq]
    exact (cartesianMarks_snd _ _ _ Y.prestable.section_eq t).symm

end Cartesian

namespace Join

variable (J : Join A B) (K : Join C D) {f : S ⟶ T}
    (u : Cartesian f A C) (v : Cartesian f B D)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

theorem lift :
    ∃ w : Cartesian f J.family K.family, J.i ≫ w.total = u.total ≫ K.i ∧
      J.j ≫ w.total = v.total ≫ K.j := by
  let _ := chart_reduced J.family
  let _ : IsReduced (pullback K.family.prestable.projection f) :=
    chart_reduced (cartesianStableFamily K.family f)
  obtain ⟨w,hw,h₁,h₂⟩ := extend_cartesian
    (A.prestable.section_eq (Fin.last m)) (B.prestable.section_eq (Fin.last n))
    J.hi J.hj (C.prestable.section_eq (Fin.last m)) (D.prestable.section_eq (Fin.last n))
    K.hi K.hj J.pushout K.meet K.cover u.square v.square (u.marks _) (v.marks _)
  refine ⟨⟨w,hw,?_⟩,h₁,h₂⟩
  intro t
  cases t using Fin.addCases with
  | left t => rw [← J.left,← K.left,Category.assoc,h₁,← Category.assoc,u.marks,Category.assoc]
  | right t => rw [← J.right,← K.right,Category.assoc,h₂,← Category.assoc,v.marks,Category.assoc]

def map : Cartesian f J.family K.family := (J.lift K u v).choose

theorem map_i : J.i ≫ (J.map K u v).total = u.total ≫ K.i := (J.lift K u v).choose_spec.1

theorem map_j : J.j ≫ (J.map K u v).total = v.total ≫ K.j := (J.lift K u v).choose_spec.2

end Join

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
