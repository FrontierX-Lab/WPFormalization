import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalCut

/-! Reduce the line case of tree cutting to normalized marked branch targets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace WP.Geometry.ComponentStability
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)


variable [IsAlgClosed K] {n : ℕ}

open SepTree.Cutting

theorem extend_line (V : Type) [CommRing V] [Algebra V K]
    (H : ∀ B : Boundary K, Extends V K B.size L π B.marks)
    (s : Fin n → (k ⟶ L)) (hn : 3 ≤ n) (hs : ∀ i, s i ≫ π = 𝟙 _)
    (hdisj : _root_.Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    Extends V K n L π s := by
  let b : Fin 3 ↪ Fin n := Fin.castLEEmb hn
  let z (a : Fin 3) := s (b a)
  have hi : Function.Injective z := by
    intro a c he
    by_contra h
    exact Set.disjoint_left.mp (hdisj (b.injective.ne h))
      (Set.mem_range_self (closedPoint K))
      ⟨closedPoint K, congrArg (fun u : k ⟶ L => u (closedPoint K)) he.symm⟩
  obtain ⟨e, ⟨he, hm⟩, _⟩ := original_projectiveLine_three_point_normalization K z
    (fun a => hs (b a)) hi
  let t (a) := s a ≫ e.hom
  have ht (a) : t a ≫ π = 𝟙 _ := by
    rw [show t a = _ from rfl, Category.assoc, he, hs]
  have hdis : _root_.Pairwise fun a c => Disjoint (Set.range (t a)) (Set.range (t c)) := by
    intro a c h
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨v,hv⟩
    exact Set.disjoint_left.mp (hdisj h) (Set.mem_range_self p)
      ⟨v, e.hom.homeomorph.injective hv⟩
  obtain ⟨U,hU,hS,ha⟩ := boundary_of_marks t ht
    (fun a => ⟨b a, hm a⟩)
  let D : Boundary K := ⟨n,hn,t,ht,hdis,U,hU,hS,ha⟩
  obtain ⟨E, u, hu, _, hw⟩ := H D
  refine ⟨E, e.hom ≫ u, ?_, hs, fun i => ?_⟩
  · have h : IsPullback e.hom π π (𝟙 k) :=
      IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
    simpa only [Category.id_comp] using h.paste_horiz hu
  · exact (Category.assoc _ _ _).symm.trans (hw i)

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
