import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingPull

/-! Restriction of a branch-preserving isomorphism recovers both attaching marks. -/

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

variable {E : StableMarkedCurveFamily S g (m + 1)} {F : StableMarkedCurveFamily S h (n + 1)}
    (J : Join A B) (L : Join E F)

def Preserves (w : J.family ⟶ L.family) : Prop :=
  Set.range (J.i ≫ w.iso.hom) = Set.range L.i ∧
  Set.range (J.j ≫ w.iso.hom) = Set.range L.j

private theorem range_pre {X Y Z : Scheme.{0}} (u : X ≅ Y) (v : Y ⟶ Z) :
    Set.range (u.hom ≫ v) = Set.range v := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨u.inv a,congrArg (fun f : Y ⟶ Z => f a) (u.inv_hom_id_assoc v)⟩

theorem preserves_of_sides {w : J.family ⟶ L.family}
    (e : A ⟶ E) (a : B ⟶ F)
    (he : J.i ≫ w.iso.hom = e.iso.hom ≫ L.i) (ha : J.j ≫ w.iso.hom = a.iso.hom ≫ L.j) :
    Preserves J L w :=
  ⟨(congrArg (fun f : A.prestable.curve ⟶ L.family.prestable.curve => Set.range f) he).trans
      (range_pre e.iso L.i),
    (congrArg (fun f : B.prestable.curve ⟶ L.family.prestable.curve => Set.range f) ha).trans
      (range_pre a.iso L.j)⟩

theorem restrict [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    (w : J.family ⟶ L.family) (hw : Preserves J L w) :
    ∃ (e : A ⟶ E) (a : B ⟶ F),
      J.i ≫ w.iso.hom = e.iso.hom ≫ L.i ∧ J.j ≫ w.iso.hom = a.iso.hom ≫ L.j := by
  let _ := chart_reduced A
  let _ := chart_reduced B
  let _ := chart_reduced E
  let _ := chart_reduced F
  obtain ⟨u,hu⟩ := reducedClosedImmersion_exists_iso_of_range_eq _ _ hw.1
  obtain ⟨v,hv⟩ := reducedClosedImmersion_exists_iso_of_range_eq _ _ hw.2
  have hp : u.hom ≫ E.prestable.projection = A.prestable.projection := by
    simpa only [Category.assoc,w.hom_over,J.hi,L.hi] using congrArg
      (· ≫ L.family.prestable.projection) hu
  have hq : v.hom ≫ F.prestable.projection = B.prestable.projection := by
    simpa only [Category.assoc,w.hom_over,J.hj,L.hj] using congrArg
      (· ≫ L.family.prestable.projection) hv
  have he : (A.prestable.marks (Fin.last m) ≫ u.hom) ≫ L.i =
      (B.prestable.marks (Fin.last n) ≫ v.hom) ≫ L.j := by
    rw [Category.assoc,Category.assoc,hu,hv,← Category.assoc,J.meet.w,Category.assoc]
  obtain ⟨s,hs,hs'⟩ := L.meet.exists_lift _ _ he
  have hid : s = 𝟙 S := by
    simpa only [Category.assoc,hp,A.prestable.section_eq,E.prestable.section_eq,Category.comp_id]
      using congrArg (· ≫ E.prestable.projection) hs
  rw [hid,Category.id_comp] at hs hs'
  refine ⟨⟨u,hp,?_⟩,⟨v,hq,?_⟩,hu.symm,hv.symm⟩
  · intro t
    cases t using Fin.lastCases with
    | last => exact hs.symm
    | cast t =>
      apply (cancel_mono L.i).mp
      rw [Category.assoc,hu,← Category.assoc,J.left,w.marks,L.left]
  intro t
  cases t using Fin.lastCases with
  | last => exact hs'.symm
  | cast t =>
    apply (cancel_mono L.j).mp
    rw [Category.assoc,hv,← Category.assoc,J.right,w.marks,L.right]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
