import Papers.WP.Proof.Topology.PlanarPuncturePartition
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledSphereTopology
import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening
import Papers.WP.Proof.Topology.PlanarJordanBridge
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Every subset is realized by an actual loop on the old planar
reference quotient, with its inherited end distinguished from the outset. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.PlanarCutoffs
open WP.Topology.PlanarPuncturePartition WP.Topology.PlanarJordanBridge
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

private def sphereComplementPlane (p : SphereRepresentative) : ({p}ᶜ : Set SphereRepresentative) ≃ₜ ℂ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩
  let e := stereographic' 2 p
  let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  exact ((Homeomorph.setCongr (stereographic'_source p).symm).trans e.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic'_target p)).trans
      ((Homeomorph.Set.univ _).trans (E.toHomeomorph.trans Complex.equivRealProdCLM.symm.toHomeomorph)))

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Old" => OrbitSurface Γ
local notation "K" => ParabolicCuspClass Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem old_ne_center (x : Old) (r : K) : oldPoint Γ x ≠ newPoint Γ r := by
  intro h
  change Sum.inl x = Sum.inr r at h
  cases h

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem center_ne_center (c r : K) (h : c ≠ r) : newPoint Γ c ≠ newPoint Γ r := by
  intro he
  change Sum.inr c = Sum.inr r at he
  exact h (Sum.inr.inj he)

/-- The original capped reference sphere with its distinguished cusp
removed has an explicit plane chart. Each feasible labelled subset is
strictly inside a genuine Jordan loop; all other original marks are
strictly outside, and the loop has an actual reference deck word. -/
theorem actual_planar_reference_loop_for_cusp_subset (hCap : ClosedPlanarBoundaryCapping)
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (hg : geometricGenus Γ hf = 0)
    (r : K) (S : Finset {c : K // c ≠ r}) :
    ∃ (E : {p : FilledPoint Γ // p ≠ newPoint Γ r} ≃ₜ ℂ) (f : ClosedLoop Old),
      f.Simple ∧
      (∀ t, E ⟨oldPoint Γ (f.map t),old_ne_center Γ _ r⟩ = (circleParam (t : ℝ)).val) ∧
      (∀ x : Old, x ∈ range f.map ↔ ‖E ⟨oldPoint Γ x,old_ne_center Γ _ r⟩‖ = 1) ∧
      (∀ j ∈ S, ‖E ⟨newPoint Γ j.val,center_ne_center Γ _ _ j.property⟩‖ < 1) ∧
      (∀ j ∉ S, 1 < ‖E ⟨newPoint Γ j.val,center_ne_center Γ _ _ j.property⟩‖) ∧
      ∃ (F : C(unitInterval,ℍ)) (γ : Γ),
        OrbitSurface.projection Γ ∘ F = f.map ∧ F 1 = (γ : SL(2,ℝ)) • F 0 := by
  classical
  obtain ⟨e₀⟩ := actual_filled_sphere_of_core_genus_zero Γ hCap hf hg
  let e := e₀.trans WP.Topology.StandardOrientable.sphereModelHomeomorph
  let e₁ : {p : FilledPoint Γ // p ≠ newPoint Γ r} ≃ₜ ({e (newPoint Γ r)}ᶜ : Set SphereRepresentative) :=
    e.subtype (fun p => by
      change p ≠ newPoint Γ r ↔ e p ∉ {e (newPoint Γ r)}
      rw [Set.mem_singleton_iff,e.injective.eq_iff])
  let e₂ := e₁.trans (sphereComplementPlane (e (newPoint Γ r)))
  let T := {c : K // c ≠ r}
  let : Finite K := finite_parabolicCuspClass Γ hf
  let : Fintype T := Fintype.ofFinite _
  let p (j : T) := e₂ ⟨newPoint Γ j.val,center_ne_center Γ _ _ j.property⟩
  have hp : Function.Injective p := by
    intro a b h
    have h' := congrArg Subtype.val (e₂.injective h)
    change Sum.inr a.val = Sum.inr b.val at h'
    exact Subtype.ext (Sum.inr.inj h')
  obtain ⟨A,hIn,hOut⟩ := exists_homeomorph_separating_finite_marks p hp S
  let E := e₂.trans A
  have hInside (j : T) (hj : j ∈ S) : ‖E ⟨newPoint Γ j.val,center_ne_center Γ _ _ j.property⟩‖ < 1 := hIn j hj
  have hOutside (j : T) (hj : j ∉ S) : 1 < ‖E ⟨newPoint Γ j.val,center_ne_center Γ _ _ j.property⟩‖ := hOut j hj
  let eOld : Old ≃ₜ range (oldPoint Γ) := (oldPoint_isOpenEmbedding Γ).isEmbedding.toHomeomorph
  let U := sphere (0:ℂ) 1
  have hOld (z : U) : (E.symm z.val).val ∈ range (oldPoint Γ) := by
    cases hz : (E.symm z.val).val with
    | inl x => exact ⟨x,by simp only [oldPoint,hz]⟩
    | inr j =>
      have hne : j ≠ r := by
        intro h
        apply (E.symm z.val).property
        exact hz.trans (congrArg (newPoint Γ) h)
      let i : T := ⟨j,hne⟩
      have he : E.symm z.val = ⟨newPoint Γ i.val,center_ne_center Γ _ _ i.property⟩ := Subtype.ext hz
      have hcoord := congrArg E he
      rw [E.apply_symm_apply] at hcoord
      have hNorm : ‖z.val‖ = 1 := by simpa only [U,mem_sphere,dist_zero_right] using z.property
      by_cases hi : i ∈ S
      · exact False.elim ((lt_irrefl (1 : ℝ)) (by simpa only [←hcoord,hNorm] using hInside i hi))
      · exact False.elim ((lt_irrefl (1 : ℝ)) (by simpa only [←hcoord,hNorm] using hOutside i hi))
  let m (z : U) : range (oldPoint Γ) := ⟨(E.symm z.val).val,hOld z⟩
  let g (z : U) : Old := eOld.symm (m z)
  have hg' : Continuous g := eOld.symm.continuous.comp
    ((continuous_subtype_val.comp (E.symm.continuous.comp continuous_subtype_val)).subtype_mk hOld)
  have hG (z : U) : E ⟨oldPoint Γ (g z),old_ne_center Γ _ r⟩ = z.val := by
    have he : oldPoint Γ (g z) = (E.symm z.val).val :=
      congrArg Subtype.val (eOld.apply_symm_apply (m z))
    have hEq : (⟨oldPoint Γ (g z),old_ne_center Γ _ r⟩ : {p : FilledPoint Γ // p ≠ newPoint Γ r}) =
        E.symm z.val := Subtype.ext he
    rw [hEq,E.apply_symm_apply]
  let f : ClosedLoop Old := {
    map := ⟨fun t => g (circleParam t.val),hg'.comp (continuous_circleParam.comp continuous_subtype_val)⟩
    closed := congrArg g circleParam_closes }
  have hSimple : f.Simple := by
    intro a ha b hb he
    apply Subtype.ext
    apply circleParam_injOn ⟨a.property.1,ha.2⟩ ⟨b.property.1,hb.2⟩
    apply Subtype.ext
    exact (hG (circleParam a.val)).symm.trans
      ((congrArg (fun x : Old => E ⟨oldPoint Γ x,old_ne_center Γ _ r⟩) he).trans
        (hG (circleParam b.val)))
  have hTrace (x : Old) : x ∈ range f.map ↔ ‖E ⟨oldPoint Γ x,old_ne_center Γ _ r⟩‖ = 1 := by
    constructor
    · rintro ⟨t,rfl⟩
      rw [show E ⟨oldPoint Γ (f.map t),old_ne_center Γ _ r⟩ = (circleParam t.val).val from
        hG (circleParam t.val)]
      simpa only [mem_sphere,dist_zero_right] using (circleParam t.val).property
    · intro h
      let z : U := ⟨E ⟨oldPoint Γ x,old_ne_center Γ _ r⟩,
        by simpa only [U,mem_sphere,dist_zero_right] using h⟩
      obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ z)
      refine ⟨⟨t,ht⟩,?_⟩
      apply (oldPoint_isOpenEmbedding Γ).injective
      exact congrArg Subtype.val (E.injective ((hG (circleParam t)).trans (congrArg Subtype.val he)))
  exact ⟨E,f,hSimple,(fun t => hG (circleParam t.val)),hTrace,hInside,hOutside,exists_deck_lift Γ f⟩

end WP.V5.Local.BorderedSource
