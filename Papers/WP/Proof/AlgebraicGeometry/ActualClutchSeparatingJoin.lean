import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableChart
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchFixedTailLift
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAttachmentConormal

/-! The ordered separating boundary over two varying pointed stable families. -/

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

structure Join (A : StableMarkedCurveFamily S g (m + 1))
    (B : StableMarkedCurveFamily S h (n + 1)) where
  family : StableMarkedCurveFamily S (g + h) (m + n)
  i : A.prestable.curve ⟶ family.prestable.curve
  j : B.prestable.curve ⟶ family.prestable.curve
  hi : i ≫ family.prestable.projection = A.prestable.projection
  hj : j ≫ family.prestable.projection = B.prestable.projection
  first : IsClosedImmersion i
  second : IsClosedImmersion j
  meet : IsPullback (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last n)) i j
  cover : Set.range i ∪ Set.range j = Set.univ
  left : ∀ t : Fin m, A.prestable.marks t.castSucc ≫ i = family.prestable.marks (t.castAdd n)
  right : ∀ t : Fin n, B.prestable.marks t.castSucc ≫ j = family.prestable.marks (t.natAdd m)

attribute [instance] Join.first Join.second

def join [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    (A : StableMarkedCurveFamily S g (m + 1)) (B : StableMarkedCurveFamily S h (n + 1)) :
    Join A B := by
  let _ : IsNoetherian S := ⟨⟩
  let _ : Finite (irreducibleComponents S) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  apply Classical.choice
  obtain ⟨E,i,j,hi,hj,hm,h₁,h₂,hp,hc,_⟩ := SepTree.Attach.stable_chart_join A B
  refine ⟨⟨E,i,j,hi,hj,h₁,h₂,hp,hc,?_,?_⟩⟩
  · intro t
    simp only [hm,Fin.addCases_left]
  intro t
  simp only [hm,Fin.addCases_right]

variable (J : Join A B)

theorem Join.pushout [IsReduced J.family.prestable.curve] :
    IsPushout (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last n)) J.i J.j :=
  SepTree.Cutting.pushout_of_cover J.meet J.cover

theorem Join.iso_left [IsReduced J.family.prestable.curve] (t : Fin m) :
    IsIso (conormalMap (J.family.prestable.marks (t.castAdd n))
      (A.prestable.marks t.castSucc) J.i (𝟙 _) ((J.left t).trans (Category.id_comp _).symm)) := by
  let _ := stableMarked_section_isClosedImmersion J.family (t.castAdd n)
  exact attachment_conormal_iso J.meet.flip ((Set.union_comm _ _).trans J.cover) _ _
    (J.left t) (A.prestable.disjoint (Fin.castSucc_ne_last t))

theorem Join.iso_right [IsReduced J.family.prestable.curve] (t : Fin n) :
    IsIso (conormalMap (J.family.prestable.marks (t.natAdd m))
      (B.prestable.marks t.castSucc) J.j (𝟙 _) ((J.right t).trans (Category.id_comp _).symm)) := by
  let _ := stableMarked_section_isClosedImmersion J.family (t.natAdd m)
  exact attachment_conormal_iso J.meet J.cover _ _ (J.right t)
    (B.prestable.disjoint (Fin.castSucc_ne_last t))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
