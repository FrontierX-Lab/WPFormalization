import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalAnalyticGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalDenseSampling

/-! An analytic determinant comparison over each full landing, including contracted fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal Retained.Valuation Clutch.Contract
open ArbitraryLogarithmic SmoothingDensity ComplexEtale ComplexEtale.Forget Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {W : Scheme.{0}} {g n e : ℕ}
    {A : Family g (n + 1)} {B : Family g n}
    (D : Drop A.family) (C : MarkedChartSpan A.ground B.ground D.old B.family W)
    (x : TripleFrame B.family) (y : TripleFrame A.family)
    (a : unit A.base ≅ markedCotangent A.family 0)
    (P : LocalChart A.ground e)
    (w : Model e → Point W)
    (hr : 2 < 2 * g + n)
    (hA : Dense (good A.family : Set A.base))
    (hw : ∀ z ∈ P.domain, w z ≫ C.left = P.point z)
    (ha : ∀ z ∈ P.domain, AnalyticPoints w z)
local notation "Q" => Reads (A := A) (B := B) D C x y a w

structure Coefficient where
  f : Model e → ℂˣ
  analytic : AnalyticOnNhd ℂ (fun z => (f z).val) P.domain
  read : ∀ z ∈ P.domain, P.point z (IsLocalRing.closedPoint ℂ) ∈ good A.family →
    Q z (f z)

include hr in
theorem reads_unique (z : Model e) (s t : ℂˣ) (hs : Q z s) (ht : Q z t) : s = t := by
  have h := calibrations_agree D C (w z) (w z ≫ C.left) (w z ≫ C.right) x y a hr
    (𝟙 _) hs ht (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  rw [Spec.preimage_id] at h
  exact h

include hr hA hw ha in
theorem coefficient_exists [IsAffine W] [Etale C.left] [IsAffine A.base] :
    Nonempty (Coefficient (A := A) (B := B) D C x y a P w) := by
  obtain ⟨f,hf,he⟩ := (sample P _ hA).glue P.isOpen Q
    (reads_unique (A := A) (B := B) D C x y a w hr) (germ D C x y a P w hr hA hw ha)
  exact ⟨⟨f,hf,he⟩⟩

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
