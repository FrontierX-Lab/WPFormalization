import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalAxialFrame
import Papers.WP.Proof.Geometry.MarkedParabolicPants.MovingKleinCoreInterior
import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! Local interiors of actual Fricke cores move in the original evaluation
topology, including when the original peripheral lengths vary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.FN WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.Geometry.HyperbolicModel.Axial

/-- The actual normalized PSL translation has exactly the complete framed
physical axis. -/
theorem actual_normalized_fricke_axis_eq_range (Q : SL(2, ℝ)) {t : ℝ} (ht : 0 < t) :
    axisSet (physicalAxisTranslation Q t) = range (conjugateAxis Q) := by
  apply axisSet_eq_range _ _ (isometry_conjugateAxis Q) _ ht
  intro x
  change (Q * diagonal t * Q⁻¹) • (Q • axis x) = Q • axis (x+t)
  simp only [mul_smul,inv_smul_smul,diagonal_axis]

/-- Each original framed axial point has a continuous motion near its
algebraic base point. The axis sets are those of the original deck word. -/
theorem actual_fricke_axis_frames_move {X : Type*} [TopologicalSpace X] {F : X → PSL2} {x₀ : X}
    (hF : ContinuousAt F x₀) (hAx : IsAxial (F x₀)) :
    ∃ Q : X → SL(2, ℝ), ContinuousAt Q x₀ ∧
      ∀ᶠ x in 𝓝 x₀, IsAxial (F x) ∧ axisSet (F x) = range (conjugateAxis (Q x)) := by
  obtain ⟨Q,hQ,h⟩ := actual_axial_frame_continuous_locally hF hAx
  refine ⟨Q,hQ,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨t,ht,he⟩ := hx
  change F x = physicalAxisTranslation (Q x) t at he
  rw [he,actual_normalized_fricke_axis_eq_range (Q x) ht]
  refine ⟨⟨conjugateAxis (Q x),isometry_conjugateAxis (Q x),t,ht,?_⟩,rfl⟩
  intro u
  change (Q x * diagonal t * (Q x)⁻¹) • (Q x • axis u) = Q x • axis (u+t)
  simp only [mul_smul,inv_smul_smul,diagonal_axis]

/-- Genuine Fricke core interiors are open in joint representation and
upper-half-plane coordinates at every original interior point. -/
theorem actual_fricke_core_interior_moving {R : CofiniteSurfaceGroup}
    {X : Type*} [TopologicalSpace X] (ρ : X → Representation R) {x₀ : X}
    (hρ : ContinuousAt ρ x₀) {z : ℍ} (hz : z ∈ interior (coreDomain (ρ x₀).hom.range)) :
    ∀ᶠ p in 𝓝 (x₀,z), (p : X × ℍ).2 ∈ interior (coreDomain (ρ p.1).hom.range) := by
  apply actual_core_interior_open_near_parameter (Γ := fun x => (ρ x).hom.range) _ hz
  intro a ha
  obtain ⟨g,hg⟩ := mem_iUnion.mp ha
  obtain ⟨hAx,ha⟩ := mem_iUnion.mp hg
  obtain ⟨w,hw⟩ := g.property
  let F (x : X) := (ρ x).hom w
  have hF : ContinuousAt F x₀ :=
    (continuous_representation_evaluation R w).continuousAt.comp' hρ
  have hAx' : IsAxial (F x₀) := by
    change IsAxial ((ρ x₀).hom w)
    rwa [hw]
  obtain ⟨Q,hQ,hAX⟩ := actual_fricke_axis_frames_move hF hAx'
  have hA₀ := mem_of_mem_nhds hAX
  have ha₀ : a ∈ range (conjugateAxis (Q x₀)) := by
    rw [← hA₀.2]
    change a ∈ axisSet ((ρ x₀).hom w)
    rwa [hw]
  obtain ⟨t,ht⟩ := ha₀
  let f (x : X) := conjugateAxis (Q x) t
  have hf : ContinuousAt f x₀ := by
    change ContinuousAt (fun x => Q x • axis t) x₀
    exact hQ.smul continuousAt_const
  refine ⟨f,hf,ht,?_⟩
  filter_upwards [hAX] with x hx
  have hr : F x ∈ (ρ x).hom.range := ⟨w,rfl⟩
  exact mem_iUnion.mpr ⟨⟨F x,hr⟩,mem_iUnion.mpr ⟨hx.1,hx.2.symm ▸ mem_range_self t⟩⟩

end WP.V5.Local.BorderedSource
