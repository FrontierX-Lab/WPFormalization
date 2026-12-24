import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.GlobalHyperbolicIsometry
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricWaistTransport
import Papers.WP.Proof.Local.Representation.Chabauty

/-! Actual vertical reflection on the native holonomy group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Topology TopologicalSpace MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking

private def JConjGL (A : GL (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  UpperHalfPlane.J * A * UpperHalfPlane.J⁻¹

private theorem JConjGL_det (A : GL (Fin 2) ℝ) :
    Matrix.GeneralLinearGroup.det (JConjGL A) = Matrix.GeneralLinearGroup.det A := by
  simp only [JConjGL,map_mul,map_inv]
  rw [mul_comm (Matrix.GeneralLinearGroup.det UpperHalfPlane.J) (Matrix.GeneralLinearGroup.det A),
    mul_assoc,mul_inv_cancel,mul_one]

private def JConjSL (A : SL(2,ℝ)) : SL(2,ℝ) :=
  let B := JConjGL (Matrix.SpecialLinearGroup.mapGL ℝ A)
  ⟨B.val,congrArg Units.val ((JConjGL_det _).trans (Matrix.SpecialLinearGroup.det_mapGL A))⟩

private theorem mapGL_JConjSL (A : SL(2,ℝ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ (JConjSL A) =
      JConjGL (Matrix.SpecialLinearGroup.mapGL ℝ A) := by
  apply Units.ext
  rfl

private theorem JConjGL_involutive : Function.Involutive JConjGL := by
  intro A
  unfold JConjGL
  calc
    _ = UpperHalfPlane.J^2 * A * (UpperHalfPlane.J^2)⁻¹ := by
      simp only [pow_two,mul_inv_rev]
      group
    _ = A := by simp only [UpperHalfPlane.J_sq,one_mul,inv_one,mul_one]

private def reflectingSL : MulAut SL(2,ℝ) where
  toFun := JConjSL
  invFun := JConjSL
  left_inv := fun A => Matrix.SpecialLinearGroup.mapGL_injective (by
    rw [mapGL_JConjSL,mapGL_JConjSL,JConjGL_involutive])
  right_inv := fun A => Matrix.SpecialLinearGroup.mapGL_injective (by
    rw [mapGL_JConjSL,mapGL_JConjSL,JConjGL_involutive])
  map_mul' A B := Matrix.SpecialLinearGroup.mapGL_injective (by
    rw [mapGL_JConjSL,map_mul,map_mul,mapGL_JConjSL,mapGL_JConjSL]
    unfold JConjGL
    group)

private theorem continuous_JConjSL : Continuous JConjSL := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun A : SL(2,ℝ) =>
    UpperHalfPlane.J.val * A.val * UpperHalfPlane.J⁻¹.val)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

private theorem reflectingSL_center :
    Subgroup.center SL(2,ℝ) ≤
      (Subgroup.center SL(2,ℝ)).comap reflectingSL.toMonoidHom := by
  intro A hA
  apply Subgroup.mem_center_iff.mpr
  intro B
  obtain ⟨C,rfl⟩ := reflectingSL.surjective B
  change reflectingSL C * reflectingSL A = reflectingSL A * reflectingSL C
  rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp hA) C]

/-- True negative-orientation conjugation on the effective group. -/
def reflectingPSL : PSL2 →* PSL2 :=
  QuotientGroup.map (Subgroup.center SL(2,ℝ)) (Subgroup.center SL(2,ℝ))
    reflectingSL.toMonoidHom reflectingSL_center

private theorem reflectingPSL_mk (A : SL(2,ℝ)) :
    reflectingPSL (QuotientGroup.mk A : PSL2) = QuotientGroup.mk (JConjSL A) := by
  rfl

theorem reflectingPSL_involutive : Function.Involutive reflectingPSL := by
  intro A
  obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective A
  rw [reflectingPSL_mk,reflectingPSL_mk]
  exact congrArg QuotientGroup.mk (reflectingSL.left_inv B)

theorem continuous_reflectingPSL : Continuous reflectingPSL := by
  apply (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center SL(2,ℝ))).continuous_comp_iff.mp
  have he : reflectingPSL ∘ QuotientGroup.mk = (QuotientGroup.mk : SL(2,ℝ) → PSL2) ∘ JConjSL :=
    funext reflectingPSL_mk
  rw [he]
  exact QuotientGroup.continuous_mk.comp continuous_JConjSL

private theorem reflectingPSL_action (A : PSL2) (z : ℍ) :
    reflectingPSL A • (UpperHalfPlane.J • z) = UpperHalfPlane.J • (A • z) := by
  obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective A
  rw [reflectingPSL_mk,mk_smul,mk_smul]
  change Matrix.SpecialLinearGroup.mapGL ℝ (JConjSL B) • (UpperHalfPlane.J • z) =
    UpperHalfPlane.J • (Matrix.SpecialLinearGroup.mapGL ℝ B • z)
  rw [mapGL_JConjSL]
  simp only [JConjGL,mul_smul,inv_smul_smul]

private def reflectingPSLHomeomorph : PSL2 ≃ₜ PSL2 where
  toEquiv :=
    { toFun := reflectingPSL
      invFun := reflectingPSL
      left_inv := reflectingPSL_involutive
      right_inv := reflectingPSL_involutive }
  continuous_toFun := continuous_reflectingPSL
  continuous_invFun := continuous_reflectingPSL

private def reflectedState (Γ : SubgroupState) : SubgroupState :=
  ⟨{ toSubgroup := Γ.group.comap reflectingPSL
     isClosed' := Γ.closedGroup.isClosed'.preimage continuous_reflectingPSL }⟩

private theorem reflectedState_preimage_hit (U : Set PSL2) :
    reflectedState ⁻¹' hit U = hit (reflectingPSLHomeomorph '' U) := by
  ext Γ
  constructor
  · rintro ⟨a,ha,hU⟩
    exact ⟨reflectingPSL a,ha,a,hU,rfl⟩
  · rintro ⟨_,ha,a,hU,rfl⟩
    exact ⟨a,ha,hU⟩

private theorem reflectedState_preimage_miss (K : Set PSL2) :
    reflectedState ⁻¹' miss K = miss (reflectingPSLHomeomorph '' K) := by
  ext Γ
  simp only [mem_preimage,miss,mem_ofPred_eq,disjoint_left]
  constructor
  · intro h a ha
    rintro ⟨b,hb,rfl⟩
    exact h (show b ∈ (reflectedState Γ).group from ha) hb
  · intro h a ha hK
    exact h (show reflectingPSL a ∈ Γ.group from ha) ⟨a,hK,rfl⟩

private theorem continuous_reflectedState : Continuous reflectedState := by
  apply continuous_generateFrom_iff.mpr
  rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
  · rw [reflectedState_preimage_hit]
    exact isOpen_generateFrom_of_mem (Or.inl
      ⟨_,reflectingPSLHomeomorph.isOpenMap U hU,rfl⟩)
  · rw [reflectedState_preimage_miss]
    exact isOpen_generateFrom_of_mem (Or.inr
      ⟨_,hK.image reflectingPSLHomeomorph.continuous,rfl⟩)

private def reflectedInto (Γ : SurfaceGroup) : (reflectedState Γ.val).group →* Γ.val.group :=
  reflectingPSL.subgroupComap Γ.val.group

private theorem reflectedInto_injective (Γ : SurfaceGroup) : Function.Injective (reflectedInto Γ) :=
  MonoidHom.subgroupComap_injective _ _ reflectingPSL_involutive.injective

private theorem reflectedSurf_discrete (Γ : SurfaceGroup) :
    DiscreteTopology (reflectedState Γ.val).group := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  exact DiscreteTopology.of_continuous_injective
    ((continuous_reflectingPSL.comp continuous_subtype_val).subtype_mk _)
    (reflectedInto_injective Γ)

private theorem reflectedSurf_torsionFree (Γ : SurfaceGroup) :
    TorsionFree (reflectedState Γ.val).group := by
  intro a m hm ha
  apply reflectedInto_injective Γ
  have h : (reflectedInto Γ a)^m = 1 := by rw [← map_pow,ha,map_one]
  simpa only [map_one] using Γ.property.2 (reflectedInto Γ a) m hm h

/-- The actual same surface with all deck actions conjugated by the
physical reflection. Discreteness and torsion freeness are transported. -/
def reflectedSurface (Γ : SurfaceGroup) : SurfaceGroup :=
  ⟨reflectedState Γ.val,reflectedSurf_discrete Γ,reflectedSurf_torsionFree Γ⟩

theorem reflectedSurface_involutive : Function.Involutive reflectedSurface := by
  intro Γ
  apply Subtype.ext
  apply WP.V5.Local.WindowGroup.states_eq_of_groups_eq
  ext a
  change reflectingPSL (reflectingPSL a) ∈ Γ.val.group ↔ a ∈ Γ.val.group
  rw [reflectingPSL_involutive]

/-- Reflection is Borel on the actual Chabauty surface groups. -/
theorem measurable_reflectedSurface : Measurable reflectedSurface :=
  ((continuous_reflectedState.comp continuous_subtype_val).subtype_mk _).measurable

/-- The actual reflection in the vertical axis through the marked
point of the hyperbolic plane. -/
def verticalReflectIsometry : DeckIsometry :=
  ⟨(Homeomorph.smul (α := ℍ) UpperHalfPlane.J).toEquiv,
    WP.Geometry.HyperbolicModel.ConvexDomain.verticalReflection_isometry⟩

theorem verticalReflectIsometry_fixes_root :
    verticalReflectIsometry UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  change ((UpperHalfPlane.J • UpperHalfPlane.I : ℍ) : ℂ) = _
  rw [UpperHalfPlane.J_smul]
  simp
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]

theorem reflectingPSL_toIsometry (a : PSL2) :
    pslToIsometryHom (reflectingPSL a) =
      (MulAut.conj verticalReflectIsometry) (pslToIsometryHom a) := by
  apply IsometryEquiv.ext
  intro z
  change reflectingPSL a • z = UpperHalfPlane.J • (a • (UpperHalfPlane.J⁻¹ • z))
  have h := reflectingPSL_action a (UpperHalfPlane.J⁻¹ • z)
  rwa [smul_inv_smul] at h

/-- This is exactly the deck conjugacy of the same physical reflection,
on the literal native deck actions used by the ball dictionary. -/
theorem reflectedSurface_deck_conjugacy (Γ : SurfaceGroup) :
    IsometricDeckConjugacy Γ (reflectedSurface Γ) verticalReflectIsometry := by
  have hC : (reflectedSurface Γ).val.group = Γ.val.group.map reflectingPSL := by
    ext a
    change reflectingPSL a ∈ Γ.val.group ↔ a ∈ Γ.val.group.map reflectingPSL
    constructor
    · intro ha
      exact Subgroup.mem_map.mpr ⟨reflectingPSL a,ha,reflectingPSL_involutive a⟩
    · rintro ⟨b,hb,rfl⟩
      rwa [reflectingPSL_involutive]
  have he : (MulAut.conj verticalReflectIsometry).toMonoidHom.comp pslToIsometryHom =
      pslToIsometryHom.comp reflectingPSL := by
    apply MonoidHom.ext
    exact fun a => (reflectingPSL_toIsometry a).symm
  change (Γ.val.group.map pslToIsometryHom).map _ = (reflectedSurface Γ).val.group.map pslToIsometryHom
  rw [hC,Subgroup.map_map,Subgroup.map_map,he]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
