import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFibreComponentCount

/-! Identify an irreducible stable rational curve with its ordered marked line. -/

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

theorem boundary_iso (hn : 3 ≤ n) (y : k ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily k 0 n) [IrreducibleSpace ↥F.prestable.curve] :
    ∃ (D : Boundary K) (h : D.size = n),
      Nonempty (F ⟶ (h ▸ D.family y : StableMarkedCurveFamily k 0 n)) := by
  let X := F.prestable.curve
  let q := F.prestable.projection
  let s := F.prestable.marks
  let _ : Flat q := F.prestable.flat
  let _ : GeometricallyReduced q := F.prestable.reduced
  let _ : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q
  have hX : (Set.univ : Set X) ∈ irreducibleComponents ↥X := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  obtain ⟨i, hc, ho, hr⟩ := actualGenusZero_closedComponent_exists_line q
    (BoundedPole.field_fibre F) _ hX
  let _ : Surjective i := ⟨Set.range_eq_univ.mp hr⟩
  let _ : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  let j := (asIso i).symm
  have hj : j.hom ≫ π = q := by
    rw [← ho]
    exact IsIso.inv_hom_id_assoc i _
  let b : Fin 3 ↪ Fin n := Fin.castLEEmb hn
  let z (a : Fin 3) := s (b a) ≫ j.hom
  have hz (a : Fin 3) : z a ≫ π = 𝟙 _ := by
    rw [show z a = _ from rfl, Category.assoc, hj, F.prestable.section_eq]
  have hi : Function.Injective z := by
    intro a c he
    have eq : s (b a) = s (b c) := (cancel_mono j.hom).mp he
    by_contra h
    exact Set.disjoint_left.mp (F.prestable.disjoint (b.injective.ne h))
      (Set.mem_range_self (closedPoint K))
      ⟨closedPoint K, congrArg (fun u : k ⟶ X => u (closedPoint K)) eq.symm⟩
  obtain ⟨d, ⟨hd, hm⟩, _⟩ := original_projectiveLine_three_point_normalization K z hz hi
  let e := j ≪≫ d
  have he : e.hom ≫ π = q := by rw [Iso.trans_hom, Category.assoc, hd, hj]
  let t (a) := s a ≫ e.hom
  have ht (a) : t a ≫ π = 𝟙 _ := by
    rw [show t a = _ from rfl, Category.assoc, he, F.prestable.section_eq]
  have hdis : _root_.Pairwise fun a c => Disjoint (Set.range (t a)) (Set.range (t c)) := by
    intro a c h
    rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨v,hv⟩
    exact Set.disjoint_left.mp (F.prestable.disjoint h) (Set.mem_range_self p)
      ⟨v, e.hom.homeomorph.injective hv⟩
  obtain ⟨U,hU,hs,ha⟩ := boundary_of_marks t ht
    (fun a => ⟨b a, (Category.assoc _ _ _).symm.trans (hm a)⟩)
  let D : Boundary K := ⟨n,hn,t,ht,hdis,U,hU,hs,ha⟩
  exact ⟨D, rfl, ⟨⟨e,he,fun _ => rfl⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
