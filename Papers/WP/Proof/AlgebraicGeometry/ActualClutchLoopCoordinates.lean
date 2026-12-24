import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopMarks
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineChartRingReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchNodeNeighbourhood

/-! Two chosen marked sections give distinct rational residues in a smooth affine chart. -/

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

abbrev point (f : B →ₐ[K] K) := Spec.map (CommRingCat.ofHom f.toRingHom)

theorem point_lift (i : pt B ⟶ X) [IsOpenImmersion i] (p : X ⟶ k)
    (hi : i ≫ p = Spec.algebraMap K B) (a : k ⟶ X) (ha : a ≫ p = 𝟙 _)
    (hw : a o ∈ Set.range i) : ∃ f : B →ₐ[K] K, point f ≫ i = a := by
  have h : Set.range a ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x o]
  let j := IsOpenImmersion.lift i a h
  have hj : j ≫ i = a := IsOpenImmersion.lift_fac _ _ _
  have he : j ≫ Spec.algebraMap K B = Spec.algebraMap K K := by
    rw [← hi,← Category.assoc,hj,ha]
    exact (Spec.map_id _).symm
  refine ⟨actualAffineOverAlgHom (B := K) j he,?_⟩
  unfold point
  rw [actualAffineOverAlgHom_specMap,hj]

theorem coordinates [IsAlgClosed K] (F : StableMarkedCurveFamily (pt K) g n)
    {i j : Fin n} (h : i ≠ j) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (u : pt A ⟶ F.prestable.curve)
      (f l : A →ₐ[K] K), Algebra.FiniteType K A ∧
      SmoothOfRelativeDimension 1 (Spec.algebraMap K A) ∧
      IsOpenImmersion u ∧ u ≫ F.prestable.projection = Spec.algebraMap K A ∧
      point f ≫ u = F.prestable.marks i ∧ point l ≫ u = F.prestable.marks j ∧ f ≠ l := by
  obtain ⟨U,hU,hs,hi,hj⟩ := mark_chart F i j
  let A := Γ(F.prestable.curve,U)
  let u := hU.fromSpec
  let p := F.prestable.projection
  let _ : Algebra K A := (Spec.preimage (u ≫ p)).hom.toAlgebra
  have he : u ≫ p = Spec.algebraMap K A := (Spec.map_preimage _).symm
  let hh : SmoothOfRelativeDimension 1 (Spec.algebraMap K A) := by rw [← he]; exact hs
  let _ := SmoothOfRelativeDimension.smooth 1 (Spec.algebraMap K A)
  have ht : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (Spec.algebraMap K A)))
  obtain ⟨f,hf⟩ := point_lift u p he _ (F.prestable.section_eq i) (hU.range_fromSpec.ge hi)
  obtain ⟨l,hl⟩ := point_lift u p he _ (F.prestable.section_eq j) (hU.range_fromSpec.ge hj)
  refine ⟨A,_,_,u,f,l,ht,hh,inferInstance,he,hf,hl,?_⟩
  intro hfl
  have hv : F.prestable.marks i = F.prestable.marks j := by rw [← hf,← hl,hfl]
  exact Set.disjoint_left.mp (F.prestable.disjoint h) (Set.mem_range_self o)
    ⟨o,congrArg (fun w => w o) hv.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
