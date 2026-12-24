import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPencilFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSectionProj

/-! Every complex stable curve has a presentation by an actual graded algebra
free over a pencil, with all primitive generator degrees at most two. -/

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
/-- The pencil has a finite multiplication table and its two standard affine opens
cover the entire Proj, which is isomorphic to the original curve over ℂ. -/
theorem exists_stablePencilPresentation (hr : 2 < 2 * g + n) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (G : ℕ → Submodule ℂ A)
      (_ : GradedAlgebra G) (s t : A), s ∈ G 1 ∧ t ∈ G 1 ∧
      Proj.basicOpen G s ⊔ Proj.basicOpen G t = ⊤ ∧
      (∃ m r : ℕ, Nonempty (Frame ℂ G s t (weight m r) none)) ∧
      ∃ a : F.prestable.curve ≅ Proj G,
        a.hom ≫ gradedProjToCoefficients G = F.prestable.projection := by
  let B := actualStableLogarithmicFiniteFrames_arbitraryBase F
  obtain ⟨d, _, s, t, hs, ht, hc, m, r, _, _, hf⟩ := exists_stablePencilFrame F B hr
  let p := F.prestable.projection
  let O := stableOpens F B
  let u := stablePower F B d
  let G := actualAffineSectionRing_grade p O u
  let e := actualAffineSectionRing_gradeInclusion p O u 1
  let _ : IsProper p := F.prestable.proper
  let _ : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  have hu (i j) : IsUnit (u i j) := (actualOpenFrameTransition O B.frame i j).isUnit.pow d
  obtain ⟨a, ha, ha'⟩ := exists_projIso p O u (fun i => (B.opens i).property)
    hu s t hs ht hc
  have he (x : actualZariskiLinePowerSections O u 1) : e x ∈ G 1 := by
    unfold G
    rw [actualAffineSectionRing_grade_eq_range]
    exact ⟨x, rfl⟩
  refine ⟨actualAffineSectionRing p O u, inferInstance, inferInstance, G, inferInstance,
    e s, e t, he s, he t, ?_, ⟨m, r, hf⟩, a, ha⟩
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := a.hom.surjective x
  change y ∈ a.hom ⁻¹ᵁ Proj.basicOpen G (e s) ⊔ a.hom ⁻¹ᵁ Proj.basicOpen G (e t)
  rw [ha' 1 one_pos s, ha' 1 one_pos t]
  exact hc.symm ▸ Opens.mem_top _

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
