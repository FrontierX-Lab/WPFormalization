import Papers.WP.Proof.Local.MarkedReference.ActualCommonGermQuotients
import Papers.WP.Proof.Local.BorderedSource.OriginalPSLQuotientMaps

/-! Every homeomorphic target of the actual cofinite reference quotient
admits an oriented original deck marking. The proof chooses the orientation
with the reference model's genuine reflection and adjusts a common local chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicCusps (horizontalCoordinates deepParabolicTruncation)
open WP.Topology WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.RelativeHomeomorphGerm WP.Topology.PlanarDiskCollarGerm
open LeanEval.Topology.ClassificationOfSurfaces

local notation "SLOrbitSurface" => WP.Geometry.HyperbolicModel.OrbitSurface
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

private theorem cofinite_reflected_chart
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area G univ ≠ ⊤) :
    ∃ (p : OpenPartialHomeomorph ℂ (SLOrbitSurface G))
      (J : SLOrbitSurface G ≃ₜ SLOrbitSurface G) (a : ℝ), 0 ∈ p.source ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), J (p z) = p (reflectedAtPhase a z)) := by
  let g := geometricGenus G hf
  let b := cuspNumber G
  let A := corePairData G hf
  let q : PairModel (deepParabolicTruncation G A.depth) (coreBoundary G A.depth) g b := A.pair
  have hv : 1 ≤ g ∨ 1 ≤ b := by
    have hs : 2 < 2*g+b := geometric_stability G hf
    omega
  let M := WP.Topology.StandardOrientable.model g b
  let B := WP.Topology.StandardOrientable.boundary g b
  let X := finiteTypeModel g b
  let U : SLOrbitSurface G ≃ₜ X := finiteTypeHomeomorph G hf
  let W : M ≃ₜ Quot (OrientableRel g b) := orientableModelHomeomorph g b hv
  let Ref := polygonModelReflection g b hv
  have hClosed : IsClosed B := by
    have he : B = q.homeomorph '' coreBoundary G A.depth := by
      ext y
      obtain ⟨x,rfl⟩ := q.homeomorph.surjective y
      rw [q.homeomorph.injective.mem_set_image]
      exact (q.mem_boundary_iff x).symm
    rw [he]
    exact q.homeomorph.isClosedMap _ (isClosed_frontier.preimage continuous_subtype_val)
  let e : X ≃ₜ X := Ref.subtype (fun x => not_congr (polygonModelReflection_boundary g b hv x))
  let J := U.trans (e.trans U.symm)
  let u (z : ball (0 : ℂ) 1) : M := W.symm (stockInteriorProjection g b z)
  have hu (z : ball (0 : ℂ) 1) : u z ∉ B := by
    change W.symm (stockInteriorProjection g b z) ∉ WP.Topology.StandardOrientable.boundary g b
    rw [orientableModel_boundary g b hv,W.apply_symm_apply]
    exact stockInteriorProjection_not_mem_freeSideSet g b hv z
  let v (z : ball (0 : ℂ) 1) : X := ⟨u z,hu z⟩
  have hvOpen : IsOpenEmbedding v := by
    have he : IsOpenEmbedding (Subtype.val : X → M) :=
      hClosed.isOpen_compl.isOpenEmbedding_subtypeVal
    exact IsOpenEmbedding.of_comp v he (W.symm.isOpenEmbedding.comp
      (stockInteriorProjection_isOpenEmbedding g b hv))
  let f (z : ball (0 : ℂ) 1) := U.symm (v z)
  have hfOpen : IsOpenEmbedding f := U.symm.isOpenEmbedding.comp hvOpen
  let _ : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  let eBall := isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ball (0 : ℂ) 1 → ℂ)
  let eF := hfOpen.toOpenPartialHomeomorph f
  let p := eBall.symm.trans eF
  have hBall : eBall.target = ball (0 : ℂ) 1 := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    ext z
    exact ⟨fun ⟨w,hw⟩ => hw ▸ w.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  have hpApply (z : ball (0 : ℂ) 1) : p z.val = f z := by
    have he : eBall.symm z.val = z := IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
    change eF (eBall.symm z.val) = f z
    rw [he,IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  let a := seamTurn g b
  refine ⟨p,J,a,?_,?_⟩
  · exact ⟨hBall.symm ▸ mem_ball_self zero_lt_one,mem_univ _⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : 0 < (1 : ℝ)))] with z hz
    have hzr : reflectedAtPhase a z ∈ ball 0 1 := by
      rw [mem_ball_zero_iff,reflectedAtPhase_norm]
      exact mem_ball_zero_iff.mp hz
    let z₀ : ball (0 : ℂ) 1 := ⟨z,hz⟩
    let z₁ : ball (0 : ℂ) 1 := ⟨reflectedAtPhase a z,hzr⟩
    change J (p z₀.val) = p z₁.val
    rw [hpApply,hpApply]
    change U.symm (e (U (U.symm (v z₀)))) = U.symm (v z₁)
    rw [U.apply_symm_apply]
    apply congrArg U.symm
    apply Subtype.ext
    change Ref (u z₀) = u z₁
    change Ref (W.symm (Quot.mk (OrientableRel g b) ⟨z,ball_subset_closedBall hz⟩)) = _
    rw [polygonModelReflection_representative]
    apply congrArg (W.symm ∘ Quot.mk (OrientableRel g b))
    apply Subtype.ext
    exact polygonReflection_matches_phase z

private theorem quotient_homeomorphism_with_common_germ
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area G univ ≠ ⊤)
    (h : SLOrbitSurface G ≃ₜ SLOrbitSurface D) :
    ∃ (H : SLOrbitSurface G ≃ₜ SLOrbitSurface D) (x : ℍ),
      ∀ᶠ w in 𝓝 x, π D w = H (π G w) := by
  obtain ⟨p,J,a,hp,hRef⟩ := cofinite_reflected_chart G hf
  obtain ⟨x,hx⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective G (p 0)
  obtain ⟨L,hLS,hL⟩ := actual_original_common_projection_chart G D x
  have hLS' : p 0 ∈ L.source := hx ▸ hLS
  let y := L (p 0)
  let : ConnectedSpace ℍ := horizontalCoordinates.symm.surjective.connectedSpace
    horizontalCoordinates.symm.continuous
  let : ConnectedSpace (SLOrbitSurface D) :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective D).connectedSpace
      (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection D)
  let a₀ : Fin 1 → SLOrbitSurface D := fun _ => h (p 0)
  let a₁ : Fin 1 → SLOrbitSurface D := fun _ => y
  have ha₀ : Injective a₀ := fun _ _ _ => Subsingleton.elim _ _
  have ha₁ : Injective a₁ := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨V,_,_,_,_,hV⟩ := SurfaceMarkedPointMotion.exists_homeomorph_matching_marks
    univ isOpen_univ isPreconnected_univ ∅ finite_empty a₀ a₁
    ha₀ ha₁ (fun _ => by simp) (fun _ => by simp)
  let H₀ := h.trans V
  let H₁ := J.trans H₀
  have hAt : H₀ (p 0) = L (p 0) := hV 0
  have hOpp : ∀ᶠ w in 𝓝 (0 : ℂ), H₁ (p w) = H₀ (p (reflectedAtPhase a w)) :=
    hRef.mono (fun w he => congrArg H₀ he)
  let e₀ := chartAt ℂ y
  let e := e₀.trans ((Homeomorph.subRight (e₀ y)).toOpenPartialHomeomorph)
  have he : y ∈ e.source := ⟨mem_chart_source ℂ y,mem_univ _⟩
  have he0 : e y = 0 := sub_self _
  obtain ⟨H,_,_,_,hNear⟩ := exists_compact_change_matching_local_chart p H₀ H₁ L e a
    hp hLS' he he0 hAt hOpp
  refine ⟨H,x,?_⟩
  have hInv : Tendsto p.symm (𝓝 (p 0)) (𝓝 0) := by
    have h := p.symm.continuousAt (p.map_source hp)
    change Tendsto p.symm (𝓝 (p 0)) (𝓝 (p.symm (p 0))) at h
    rwa [p.left_inv hp] at h
  have hQ : ∀ᶠ q in 𝓝 (p 0), H q = L q := by
    filter_upwards [hInv.eventually hNear,p.open_target.mem_nhds (p.map_source hp)] with q hq hqt
    rwa [p.right_inv hqt] at hq
  have hX : Tendsto (π G) (𝓝 x) (𝓝 (p 0)) := hx ▸
    (WP.Geometry.HyperbolicModel.OrbitSurface.continuous_projection G).continuousAt
  filter_upwards [hX.eventually hQ,hL] with w hw hl
  exact hl.symm.trans hw.symm

/-- A homeomorphic actual target of the cofinite reference quotient has
an oriented marking for some actual identification of its true deck. -/
theorem exists_oriented_cofinite_reference_marking (R : CofiniteSurfaceGroup) (T : SurfaceGroup)
    (h : OrbitSurface R.val ≃ₜ OrbitSurface T) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Deck R.val ≃* Deck T), IsotopicToIdentity F ∧
      ∀ (a : Deck R.val) z, F ((a : PSL2) • z) = (e a : PSL2) • F z := by
  let r := classicalLift (Deck R.val) R.val.property.2
  let l := classicalLift (Deck T) T.property.2
  let : DiscreteTopology r.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul r.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck T) T.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck T) T.property.2
  let E := liftHomeomorph R.val r
  let D := liftHomeomorph T l
  let h₀ := E.trans (h.trans D.symm)
  obtain ⟨H,x,hx⟩ := quotient_homeomorphism_with_common_germ r.group l.group
    (actual_reference_native_finite_area R r) h₀
  let H₀ := E.symm.trans (H.trans D)
  have hCommon : ∀ᶠ w in 𝓝 x, projection T w = H₀ (projection R.val w) := by
    filter_upwards [hx] with w hw
    have hm := congrArg D hw
    change projection T w = D (H (π r.group w)) at hm
    change projection T w = D (H (E.symm (E (π r.group w))))
    rwa [E.symm_apply_apply]
  obtain ⟨F,e,_,hIso,hF⟩ :=
    original_PSL_quotients_homeomorph_lift_of_common_local_id R.val T r l H₀ x hCommon
  exact ⟨F,e,hIso,hF⟩

end WP.V5.Local.BorderedSource
