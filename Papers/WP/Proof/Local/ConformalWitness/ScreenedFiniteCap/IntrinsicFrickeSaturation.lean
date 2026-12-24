import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickePSLInvariant
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReflectFrickeGroup
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeCount

/-! A real Fricke screen and its reflected native groups give an
intrinsic Borel screen on the actual surface-group space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral WP.V5.Local.AreaRootedClasses
open WP.V5.Local.WindowGroup WP.External.HyperbolicPacking

theorem compose_native_deck_conjugacy {Γ Δ Λ : SurfaceGroup} {E F : DeckIsometry}
    (hE : IsometricDeckConjugacy Γ Δ E) (hF : IsometricDeckConjugacy Δ Λ F) :
    IsometricDeckConjugacy Γ Λ (F*E) := by
  unfold IsometricDeckConjugacy at hE hF ⊢
  have h := hF
  rw [←hE,Subgroup.map_map] at h
  have he : (MulAut.conj F).toMonoidHom.comp (MulAut.conj E).toMonoidHom =
      (MulAut.conj (F*E)).toMonoidHom := by
    apply MonoidHom.ext
    intro a
    change F*(E*a*E⁻¹)*F⁻¹ = (F*E)*a*(F*E)⁻¹
    group
  rwa [he] at h

private theorem native_deck_conjugacy_refl (Γ : SurfaceGroup) : IsometricDeckConjugacy Γ Γ 1 := by
  change (Γ.val.group.map pslToIsometryHom).map (MulAut.conj 1).toMonoidHom =
    Γ.val.group.map pslToIsometryHom
  have he : (MulAut.conj (1 : DeckIsometry)).toMonoidHom = MonoidHom.id DeckIsometry := by
    apply MonoidHom.ext
    intro a
    change 1 * a * 1⁻¹ = a
    simp
  rw [he,Subgroup.map_id]

theorem psl_conjugate_surface_eq_reframed {Γ Δ : SurfaceGroup} (g : PSL2)
    (h : IsometricDeckConjugacy Γ Δ (pslToIsometryHom g)) :
    Δ = reframedSurface Γ g⁻¹ := by
  unfold IsometricDeckConjugacy at h
  apply Subtype.ext
  apply states_eq_of_groups_eq
  apply Subgroup.map_injective pslToIsometryHom_injective
  have hc : (MulAut.conj (pslToIsometryHom g)).toMonoidHom.comp pslToIsometryHom =
      pslToIsometryHom.comp (MulAut.conj g).toMonoidHom := by
    apply MonoidHom.ext
    intro a
    change pslToIsometryHom g*pslToIsometryHom a*(pslToIsometryHom g)⁻¹ =
      pslToIsometryHom (g*a*g⁻¹)
    simp only [map_mul,map_inv]
  rw [Subgroup.map_map,hc,← Subgroup.map_map] at h
  have hg := reframed_group_map Γ g⁻¹
  rw [inv_inv] at hg
  rw [←hg,h]

/-- Every actual isometry of deck actions is either an original PSL
reframe or an original PSL reframe after the true vertical reflection. -/
theorem native_conjugacy_reframe_or_reflection
    (Γ Δ : SurfaceGroup) (E : DeckIsometry) (h : IsometricDeckConjugacy Γ Δ E) :
    ∃ g : PSL2, Δ = reframedSurface Γ g ∨ Δ = reframedSurface (reflectedSurface Γ) g := by
  obtain ⟨A,hA | hA⟩ := hyperbolic_isometry_eq_SL_or_reflection E E.isometry
  · let g : PSL2 := QuotientGroup.mk A
    have hEq : E = pslToIsometryHom g := by
      apply IsometryEquiv.ext
      intro z
      change E z = g • z
      exact hA z
    refine ⟨g⁻¹,Or.inl (psl_conjugate_surface_eq_reframed g (hEq ▸ h))⟩
  · let g : PSL2 := QuotientGroup.mk A
    have hEq : E = pslToIsometryHom g * verticalReflectIsometry := by
      apply IsometryEquiv.ext
      intro z
      change E z = g • (UpperHalfPlane.J • z)
      exact hA z
    have he : E*verticalReflectIsometry⁻¹ = pslToIsometryHom g := by
      rw [hEq,mul_assoc,mul_inv_cancel,mul_one]
    have hC : IsometricDeckConjugacy (reflectedSurface Γ) Δ (pslToIsometryHom g) :=
      he ▸ compose_native_deck_conjugacy (isometricDeckConjugacy_symm (reflectedSurface_deck_conjugacy Γ)) h
    exact ⟨g⁻¹,Or.inr (psl_conjugate_surface_eq_reframed g hC)⟩

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- The full physical isometry image of the original compact screen,
represented as a direct union of two actual native group tests. -/
def groupInIntrinsicFrickeScreen (Γ : SurfaceGroup) : Prop :=
  groupInFrickeScreen S Z σ Γ ∨ groupInFrickeScreen S Z σ (reflectedSurface Γ)

theorem groupInIntrinsicFrickeScreen_iff_deck_orbit (Γ : SurfaceGroup) :
    groupInIntrinsicFrickeScreen S Z σ Γ ↔
      ∃ (Δ : SurfaceGroup) (E : DeckIsometry), IsometricDeckConjugacy Γ Δ E ∧
        groupInFrickeScreen S Z σ Δ := by
  constructor
  · intro h
    exact h.elim (fun h => ⟨Γ,1,native_deck_conjugacy_refl Γ,h⟩)
      (fun h => ⟨_,verticalReflectIsometry,reflectedSurface_deck_conjugacy Γ,h⟩)
  · rintro ⟨Δ,E,h,hΔ⟩
    obtain ⟨g,hg | hg⟩ := native_conjugacy_reframe_or_reflection Γ Δ E h
    · exact Or.inl ((groupInFrickeScreen_reframed_iff S Z σ Γ g).mp (hg ▸ hΔ))
    · exact Or.inr ((groupInFrickeScreen_reframed_iff S Z σ (reflectedSurface Γ) g).mp (hg ▸ hΔ))

/-- Both directions of intrinsic membership hold under the full actual
isometry group, including a reflection and arbitrary frame changes. -/
theorem groupInIntrinsicFrickeScreen_isometric_iff
    (Γ Δ : SurfaceGroup) (E : DeckIsometry) (h : IsometricDeckConjugacy Γ Δ E) :
    groupInIntrinsicFrickeScreen S Z σ Γ ↔ groupInIntrinsicFrickeScreen S Z σ Δ := by
  rw [groupInIntrinsicFrickeScreen_iff_deck_orbit,groupInIntrinsicFrickeScreen_iff_deck_orbit]
  constructor
  · rintro ⟨Λ,F,hF,hΛ⟩
    exact ⟨Λ,F*E⁻¹,compose_native_deck_conjugacy (isometricDeckConjugacy_symm h) hF,hΛ⟩
  · rintro ⟨Λ,F,hF,hΛ⟩
    exact ⟨Λ,F*E,compose_native_deck_conjugacy h hF,hΛ⟩

/-- The full physical screen is Borel without projecting an uncountable
isometry relation. Vertical reflection is a Borel native map. -/
theorem measurableSet_groupInIntrinsicFrickeScreen
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) :
    MeasurableSet {Γ : SurfaceGroup | groupInIntrinsicFrickeScreen S Z σ Γ} := by
  have h := measurableSet_groupInFrickeScreen S Z b hb σ hσ
  exact h.union (h.preimage measurable_reflectedSurface)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
