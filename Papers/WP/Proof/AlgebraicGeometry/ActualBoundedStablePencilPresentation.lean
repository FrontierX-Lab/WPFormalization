import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPencilFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedSimplePoleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFibreComponentCount
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSectionProj

/-! A numerical bound on the actual stable-curve presentation in terms of genus and marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1800000 in
-- Package the actual section algebra with its ground grading and reconstruction isomorphism.
/-- The bounded pencil has a finite table and its two standard affine opens
cover the entire Proj, which is isomorphic to the original curve over ℂ. -/
theorem exists_boundedStablePencilPresentation (hr : 2 < 2 * g + n) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (G : ℕ → Submodule ℂ A)
      (_ : GradedAlgebra G) (s t : A), s ∈ G 1 ∧ t ∈ G 1 ∧
      Proj.basicOpen G s ⊔ Proj.basicOpen G t = ⊤ ∧
      (∃ m r : ℕ, m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
        Nonempty (Frame ℂ G s t (weight m r) none)) ∧
      ∃ a : F.prestable.curve ≅ Proj G,
        a.hom ≫ gradedProjToCoefficients G = F.prestable.projection := by
  let p := F.prestable.projection
  let Y := F.prestable.curve
  let _ : IsProper p := F.prestable.proper
  let _ : Flat p := F.prestable.flat
  let _ : GeometricallyReduced p := F.prestable.reduced
  let _ : IsReduced Y := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  let H := BoundedPole.field_fibre F
  obtain ⟨C⟩ := BoundedPole.simple_chart p H
  let d := 2 * g + 2
  obtain ⟨s,t,hO,hs,ht,hc,m,r,hm,hf⟩ := C.bounded_frame H d le_rfl
  have hCard : Nat.card (IrreducibleComponent Y) + 2 ≤ 2 * g + n :=
    BoundedPole.stable_component_bound F hr
  have hBound : m ≤ 1 + d * (2 * g + n) := by
    have h' := Nat.mul_le_mul_left d (show Nat.card (IrreducibleComponent Y) ≤ 2 * g + n by omega)
    exact (Nat.le_add_left m 2).trans (hm.trans (Nat.add_le_add_left h' 1))
  let O := C.opens
  let u := C.transition d
  let G := actualAffineSectionRing_grade p O u
  let e := actualAffineSectionRing_gradeInclusion p O u 1
  let _ : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  obtain ⟨a, ha, ha'⟩ := exists_projIso p O u hO (C.units d) s t hs ht hc
  have he (x : actualZariskiLinePowerSections O u 1) : e x ∈ G 1 := by
    unfold G
    rw [actualAffineSectionRing_grade_eq_range]
    exact ⟨x, rfl⟩
  refine ⟨actualAffineSectionRing p O u, inferInstance, inferInstance, G, inferInstance,
    e s, e t, he s, he t, ?_, ⟨m, r, hBound, hf⟩, a, ha⟩
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := a.hom.surjective x
  change y ∈ a.hom ⁻¹ᵁ Proj.basicOpen G (e s) ⊔ a.hom ⁻¹ᵁ Proj.basicOpen G (e t)
  rw [ha' 1 one_pos s, ha' 1 one_pos t]
  exact hc.symm ▸ Opens.mem_top _

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
