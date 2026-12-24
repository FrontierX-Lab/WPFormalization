import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeImage

/-! Local two-coordinate models with open images, including the retained marked disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

def retained (j : Z ⟶ F.prestable.curve) (x : Point Z) : Prop :=
  ∃ i, x ≫ j = (x ≫ j ≫ p) ≫ F.prestable.marks i

def regularAt (j : Z ⟶ F.prestable.curve) (x : Point Z) : Prop :=
  j (x o) ∈ (p).smoothLocus ∧ ¬ retained F j x

structure LocalPair (j : Z ⟶ F.prestable.curve) (x : Point Z) where
  X : Point Z → ℂ
  Y : Point Z → ℂ
  parameter : Point S → ℂ
  left : X x = 0
  right : Y x = 0
  regular : ∀ᶠ u in around x, Tendsto X (around u) (𝓝 (X u)) ∧
    Tendsto Y (around u) (𝓝 (Y u)) ∧
    (∀ (f : ℂ → Point Z) (a : ℂ), f a = u → AnalyticPoints f a →
      AnalyticAt ℂ (X ∘ f) a ∧ AnalyticAt ℂ (Y ∘ f) a) ∧
    X u * Y u = parameter (u ≫ j ≫ p) ∧
    (X u ≠ 0 ∨ Y u ≠ 0 → regularAt F j u) ∧
    (Smooth (pullback.snd p (u ≫ j ≫ p)) → parameter (u ≫ j ≫ p) = 0 →
      Y u = 0 ∧ (X u = 0 → retained F j u))
  unique : ∃ U ∈ around x, ∀ u ∈ U, ∀ v ∈ U, u ≫ j ≫ p = v ≫ j ≫ p →
    X u = X v → Y u = Y v → u = v
  image : ∀ U ∈ around x, ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in around (x ≫ j ≫ p),
    ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < r → a * b = parameter s → (parameter s = 0 → b = 0) →
      ∃ u ∈ U, u ≫ j ≫ p = s ∧ X u = a ∧ Y u = b

theorem mark_regular (i : Fin n) (s : S) : F.prestable.marks i s ∈ (p).smoothLocus := by
  let D := F.prestable.smoothMarks i
  let _ := D.open_j
  let _ := D.smooth
  rw [← D.factor,Scheme.Hom.comp_apply]
  change D.sectionLift s ∈ D.j ⁻¹ᵁ (p).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

theorem avoid_mark [IsAffine Z] (j : Z ⟶ F.prestable.curve) (x : Point Z) (i : Fin n)
    (h : j (x o) ∉ Set.range (F.prestable.marks i)) :
    ∀ᶠ u in around x, u ≫ j ≠ (u ≫ j ≫ p) ≫ F.prestable.marks i := by
  have _ : IsClosedImmersion (F.prestable.marks i ≫ p) := by
    rw [F.prestable.section_eq]
    infer_instance
  let _ := IsClosedImmersion.of_comp (F.prestable.marks i) (p)
  let V : F.prestable.curve.Opens :=
    ⟨(Set.range (F.prestable.marks i))ᶜ,
      (F.prestable.marks i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let k := (j ⁻¹ᵁ V).ι
  have hs : Set.range x ⊆ Set.range k := by
    rintro _ ⟨u,rfl⟩
    rw [Subsingleton.elim u (IsLocalRing.closedPoint ℂ)]
    exact ⟨⟨_,h⟩,rfl⟩
  let v := IsOpenImmersion.lift k x hs
  obtain ⟨w,_,hw⟩ := (point_self x).open_lift k (v := v) (IsOpenImmersion.lift_fac _ _ _)
  filter_upwards [hw] with u hu he
  have hv : j (u o) ∉ Set.range (F.prestable.marks i) := by
    change j ((id u) o) ∉ _
    rw [← hu]
    exact (w u o).property
  exact hv ⟨_,congrArg (fun b : Point F.prestable.curve => b o) he.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
