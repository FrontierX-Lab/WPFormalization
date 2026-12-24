import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCoreBoundaryWords
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeMovingCoreInterior

/-! The physical exterior is open at each original exterior point. One
exact original positive peripheral word witnesses the separating wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.Classification

private theorem orient_moving_axis_frame {X : Type*} [TopologicalSpace X]
    (Q : X → SL(2, ℝ)) {x₀ : X} (hQ : ContinuousAt Q x₀) (o : ℍ)
    (ho : o ∉ range (conjugateAxis (Q x₀))) :
    ∃ F : X → SL(2, ℝ), ContinuousAt F x₀ ∧ 0 < ((F x₀)⁻¹ • o).re ∧
      ∀ x, range (conjugateAxis (F x)) = range (conjugateAxis (Q x)) := by
  have hn : ((Q x₀)⁻¹ • o).re ≠ 0 := fun he => ho ((frame_axis_iff (Q x₀) o).mpr he)
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · let F (x : X) := Q x * quarterTurn
    refine ⟨F,hQ.mul continuousAt_const,?_,fun x => ?_⟩
    · change 0 < (((Q x₀ * quarterTurn)⁻¹) • o).re
      rw [mul_inv_rev,mul_smul]
      exact quarterTurn_inv_positive ((Q x₀)⁻¹ • o) hneg
    · exact WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn (Q x)
  · exact ⟨Q,hQ,hpos,fun _ => rfl⟩

/-- If every strictly positive original peripheral length stays positive
locally, the actual Fricke core exterior is open in the joint physical
coordinates. Values of zero lengths may vary off the base point. -/
theorem actual_fricke_core_exterior_moving {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {X : Type*} [TopologicalSpace X]
    (L : X → Fin n → ℝ) (ρ : ∀ x, MarkedRepresentation P (L x)) {x₀ : X}
    (hρ : ContinuousAt (fun x => (ρ x).val) x₀)
    (hL : ∀ i, 0 < L x₀ i → ∀ᶠ x in 𝓝 x₀, 0 < L x i)
    {z : ℍ} (hz : z ∉ coreDomain (ρ x₀).val.hom.range) :
    ∀ᶠ p in 𝓝 (x₀,z), (p : X × ℍ).2 ∉ coreDomain (ρ p.1).val.hom.range := by
  let C (x : X) := coreDomain (ρ x).val.hom.range
  obtain ⟨o,ho⟩ := (ρ x₀).property.core_interior_nonempty
  obtain ⟨i,hi,d,wall,hWall,hOutside⟩ := actual_fricke_exterior_has_peripheral_wall (ρ x₀) o ho z hz
  let w := d * P.generator i * d⁻¹
  let g (x : X) := (ρ x).val.hom w
  have hg : ContinuousAt g x₀ := (continuous_representation_evaluation R w).continuousAt.comp' hρ
  have hAx := (actual_fricke_peripheral_conjugate_axis_frontier (ρ x₀) i hi d).1
  obtain ⟨Q,hQ,hMoving⟩ := actual_fricke_axis_frames_move hg hAx
  have hBase : range (conjugateAxis (Q x₀)) = wall.val :=
    (mem_of_mem_nhds hMoving).2.symm.trans hWall.symm
  have hoQ : o ∉ range (conjugateAxis (Q x₀)) := by
    rw [hBase]
    exact fun h => disjoint_interior_frontier.le_bot ⟨ho,wall.property.choose_spec.2 h⟩
  obtain ⟨F,hF,hFo,hFaxis⟩ := orient_moving_axis_frame Q hQ o hoQ
  let O := wallFrame (C x₀) o ho wall
  have hFz : ((F x₀)⁻¹ • z).re < 0 :=
    (same_axis_positive_negative_iff O (F x₀)
      ((wallFrame_spec _ o ho wall).1.trans ((hFaxis x₀).trans hBase).symm)
      o (wallFrame_spec _ o ho wall).2 hFo z).mp hOutside
  have hNearO : ∀ᶠ x in 𝓝 x₀, o ∈ interior (C x) := by
    have ht : Tendsto (fun x : X => (x,o)) (𝓝 x₀) (𝓝 (x₀,o)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.eventually (actual_fricke_core_interior_moving (fun x => (ρ x).val) hρ ho)
  have hFpos : ∀ᶠ x in 𝓝 x₀, 0 < ((F x)⁻¹ • o).re :=
    (UpperHalfPlane.continuous_re.continuousAt.comp' (hF.inv.smul continuousAt_const)).eventually
      (lt_mem_nhds hFo)
  have hLeft : ContinuousAt (fun p : X × ℍ => F p.1) (x₀,z) :=
    hF.comp' continuous_fst.continuousAt
  have hRight : ContinuousAt (Prod.snd : X × ℍ → ℍ) (x₀,z) := continuous_snd.continuousAt
  have hFn : ContinuousAt (fun p : X × ℍ => ((F p.1)⁻¹ • p.2).re) (x₀,z) :=
    UpperHalfPlane.continuous_re.continuousAt.comp' (hLeft.inv.smul hRight)
  have hFneg : ∀ᶠ p in 𝓝 (x₀,z), ((F p.1)⁻¹ • (p : X × ℍ).2).re < 0 :=
    hFn.eventually (gt_mem_nhds hFz)
  have hProd : Tendsto (Prod.fst : X × ℍ → X) (𝓝 (x₀,z)) (𝓝 x₀) := continuous_fst.continuousAt
  filter_upwards [hProd.eventually hNearO,hProd.eventually hFpos,hFneg,
    hProd.eventually (hL i hi),hProd.eventually hMoving] with p hO hPos hNeg hp hQp
  have hAxis : range (conjugateAxis (F p.1)) ⊆ frontier (C p.1) := by
    rw [hFaxis,← hQp.2]
    exact (actual_fricke_peripheral_conjugate_axis_frontier (ρ p.1) i hp d).2
  let V : BoundaryWall (C p.1) := ⟨range (conjugateAxis (F p.1)),F p.1,rfl,hAxis⟩
  have hn : p.2 ∈ wallOutside (C p.1) o hO V :=
    (same_axis_positive_negative_iff (F p.1) (wallFrame _ o hO V)
      (wallFrame_spec _ o hO V).1.symm o hPos (wallFrame_spec _ o hO V).2 p.2).mp hNeg
  exact Set.disjoint_left.mp (wallOutside_disjoint_domain _ (coreDomain_convex _) o hO V) hn

end WP.V5.Local.BorderedSource
