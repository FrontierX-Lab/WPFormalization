import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopOrdered

/-! The action at the distinguished node fixes both branches or exchanges them. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch
variable {C D E : StableMarkedCurveFamily (pt K) g (n + 2)}
variable (P : Pair C) (Q : Pair D) (R : Pair E)
variable [IsAlgClosed K]
local notation "X₀" => C.prestable.curve
local notation "a₀" => C.prestable.marks 0 o
local notation "b₀" => C.prestable.marks 1 o

abbrev Fix := {v : Arrows P P // v.iso.hom P.origin = P.origin}

def source (u : Fix P) : X₀ ≅ X₀ := (unpin P P u.val u.property).exists.choose

theorem source_eq (u : Fix P) :
    (source P u).hom ≫ P.m = P.m ≫ u.val.iso.hom :=
  (unpin P P u.val u.property).exists.choose_spec

omit [IsAlgClosed K] in
theorem distinct : (a₀) ≠ (b₀) := by
  intro h
  exact Set.disjoint_left.mp (C.prestable.disjoint
    (show (0 : Fin (n + 2)) ≠ 1 from zero_ne_one)) (Set.mem_range_self o) ⟨o,h.symm⟩

theorem dichotomy (u : Fix P) :
    ((source P u).hom (a₀) = (a₀) ∧ (source P u).hom (b₀) = (b₀)) ∨
    ((source P u).hom (a₀) = (b₀) ∧ (source P u).hom (b₀) = (a₀)) := by
  have h (x : X₀) (hx : P.m x = P.origin) :
      (source P u).hom x = (a₀) ∨ (source P u).hom x = (b₀) := by
    apply (P.point_fibre _).mp
    rw [← Scheme.Hom.comp_apply,source_eq,Scheme.Hom.comp_apply,hx]
    exact u.property
  have hn := (source P u).hom.isOpenEmbedding.injective.ne (distinct (C := C))
  rcases h _ P.first with ha|ha
  · exact Or.inl ⟨ha,(h _ P.second).resolve_left (fun e => hn (ha.trans e.symm))⟩
  exact Or.inr ⟨ha,(h _ P.second).resolve_right (fun e => hn (ha.trans e.symm))⟩

theorem ordered_iff (u : Fix P) :
    ordered P P u.val ↔ (source P u).hom (a₀) = (a₀) := by
  refine ⟨fun h => h.2 _ (source_eq P u) 0 (by simp),fun ha => ⟨u.property,?_⟩⟩
  have hb := ((dichotomy P u).resolve_right fun e => distinct (C := C) (ha.symm.trans e.1)).2
  intro w hw i hi
  rw [(unpin P P u.val u.property).unique hw (source_eq P u)]
  have h : i = 0 ∨ i = 1 := by
    rcases show i.val = 0 ∨ i.val = 1 from by omega with h|h
    · exact Or.inl (Fin.ext (by simpa using h))
    exact Or.inr (Fin.ext (by simpa using h))
  rcases h with rfl|rfl
  · exact ha
  exact hb

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
