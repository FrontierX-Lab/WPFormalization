import Papers.WP.Proof.AlgebraicGeometry.ActualValuedConicAcyclicChart

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

namespace Clean

/-- A Cartesian identification of two restrictions transports acyclicity. -/
theorem transport {c : S ⟶ T} {d : V ⟶ W} {a : U ⟶ T} {b : U ⟶ W}
    {i : Y ⟶ S} {j : Y ⟶ V} {p : Y ⟶ U}
    (h : IsPullback i p c a) (k : IsPullback j p d b)
    (H : ActualContractionAcyclicChart c a) : ActualContractionAcyclicChart d b := by
  intro Z _ l _
  have hd := IsPullback.of_hasPullback d (l ≫ b)
  have hg := (hd.of_right' k).paste_horiz h
  obtain ⟨h₀,h₁⟩ := H l
  constructor
  · rw [← hg.isoPullback_hom_snd, Scheme.Hom.comp_appTop]
    infer_instance
  · exact (nativeStructureCohomologyAddIso hg.isoPullback 1).toEquiv.subsingleton_congr.mp h₁

/-- An open acyclic chart supplies all affine étale test points in its image. -/
theorem refine_chart {c : S ⟶ T} {a : U ⟶ T} [IsOpenImmersion a]
    (h : ActualContractionAcyclicChart c a) {x : T} (hx : x ∈ Set.range a) :
    ∃ (V : Scheme.{0}) (b : V ⟶ T) (z : V), b z = x ∧ IsAffine V ∧ Etale b ∧
      ActualContractionAcyclicChart c b := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨j,z,hz⟩ := U.affineCover.exists_eq y
  exact ⟨_, U.affineCover.f j ≫ a,z,congrArg a hz,inferInstance,inferInstance,h.precomp _⟩

def Covered (c : S ⟶ T) : Prop :=
  ∀ x : T, ∃ (U : Scheme.{0}) (a : U ⟶ T) (z : U), a z = x ∧ IsAffine U ∧ Etale a ∧
    ActualContractionAcyclicChart c a

theorem covered {c : S ⟶ T} {i : U ⟶ T} {j : V ⟶ T}
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    (hi : ActualContractionAcyclicChart c i) (hj : ActualContractionAcyclicChart c j) :
    Covered c := fun x => (hc x).elim (refine_chart hi) (refine_chart hj)

theorem clean {c : S ⟶ T} {q : T ⟶ Spec (CommRingCat.of R)}
    [IsProper c] [IsProper q] (h : Covered c) (h₀ : IsIso q.appTop) (h₁ : Acyclic T) :
    IsIso (c ≫ q).appTop ∧ Acyclic S := by
  constructor
  · have : IsIso c.appTop := actualContraction_app_isIso_of_acyclicCover c
      (exists_actualContractionAcyclicAffineOpen_at c q h) ⊤
    rw [Scheme.Hom.comp_appTop]
    infer_instance
  · exact (actualContractionNativeH1Equiv c q h).toEquiv.subsingleton_congr.mp h₁

end Clean

end WP.AlgebraicGeometry.MarkedCurves.SepTree
