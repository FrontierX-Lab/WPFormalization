import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRelativeGreenGeometricDiagonal
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.ActualNativeParabolicCusp.WidthDictionary
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.SignedConjugacyUnfolding

/-! The actual weighted parabolic Green classes unfold in their own
primitive cusp models, with the physical quotient measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualTraceDeterministic

namespace WP.V5.Spectral.SchulzeExact

private theorem original_parabolic_model_frame (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a : Γ) (ha : (a : SL(2, ℝ)).val.IsParabolic) :
    ∃ (P : SL(2, ℝ)) (δ : Γ) (q : ℝ) (m : ℕ),
      (q = 1 ∨ q = -1) ∧ 0 < m ∧ a = δ^m ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η^k ≠ δ) ∧
      (∀ y : ℍ, (δ : SL(2, ℝ)) • (P • y) = P • (q +ᵥ y)) ∧
      Subgroup.centralizer ({a} : Set Γ) = Subgroup.zpowers δ ∧
      (∀ z : ℍ, dist z (a • z) = dist (P⁻¹ • z) (((m : ℝ)*q) +ᵥ (P⁻¹ • z))) := by
  have hne : a ≠ 1 := by
    intro he
    subst a
    exact ha.1 ⟨1, by simp⟩
  have hpar := WP.V5.Spectral.ActualCuspCountProof.matrix_parabolic_trace
    (a : SL(2, ℝ)) ha
  obtain ⟨P₀,δ,q₀,m,hq₀,hm,hF₀,_,_,hPrim,hRoot,hCent⟩ :=
    exists_actual_parabolic_cusp_frame Γ a hne hpar
  obtain ⟨P,q,hq,hF⟩ := WP.V5.Stage1.NativeCusp.signed_unit_width_frame P₀ δ q₀ hq₀ hF₀
  have hAct : ∀ y : ℍ, (δ : SL(2, ℝ)) • (P • y) = P • (q +ᵥ y) := by
    intro y
    simpa using framed_parabolic_zpow P δ q hF (1 : ℤ) y
  have hC : Subgroup.centralizer ({a} : Set Γ) = Subgroup.zpowers δ := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_zpowers_iff]
    exact (hCent g).trans (exists_congr (fun _ => eq_comm))
  have hD (z : ℍ) :
      dist z (a • z) = dist (P⁻¹ • z) (((m : ℝ)*q) +ᵥ (P⁻¹ • z)) := by
    let y := P⁻¹ • z
    have hy : P • y = z := smul_inv_smul P z
    calc
      dist z (a • z) = dist (P • y) ((a : SL(2, ℝ)) • (P • y)) := by
        rw [hy]
        rfl
      _ = dist (P • y) (P • (((m : ℝ)*q) +ᵥ y)) := by
        rw [hRoot, ← zpow_natCast, Subgroup.coe_zpow, framed_parabolic_zpow P δ q hF,
          Int.cast_natCast]
      _ = _ := (isometry_smul ℍ P).dist_eq _ _
  exact ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,hC,hD⟩

/-- One unit frame on the actual primitive cusp unfolds the original
conjugacy class for every measurable radial profile. The cutoff in the
original quotient is carried to the same primitive model. -/
theorem original_parabolic_class_model_unfolding
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (ha : (a : SL(2, ℝ)).val.IsParabolic) :
    ∃ (P : SL(2, ℝ)) (δ : Γ) (q : ℝ) (m : ℕ),
      (q = 1 ∨ q = -1) ∧ 0 < m ∧ a = δ^m ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η^k ≠ δ) ∧
      (∀ y : ℍ, (δ : SL(2, ℝ)) • (P • y) = P • (q +ᵥ y)) ∧
      ∀ (K : ℝ → ℝ), Measurable K →
      let model (z : ℍ) :=
        let y := P⁻¹ • z
        K (dist y (((m : ℝ) * q) +ᵥ y))
      (∀ z : ℍ, (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}, K (dist z (d.val • z))) =
        ∑' g : Γ ⧸ Subgroup.zpowers δ, model (g.out⁻¹ • z)) ∧
      (∀ (w : OrbitSurface Γ → ℝ) (hw : Measurable w)
        (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.zpowers δ) t volume),
        let row (z : ℍ) := ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
          w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))
        IntegrableOn (fun z => w (OrbitSurface.projection Γ z) * model z) t →
          IntegrableOn row (OrbitSurface.fundamentalDomain Γ) ∧
          (∫ z in OrbitSurface.fundamentalDomain Γ, row z) =
            ∫ z in t, w (OrbitSurface.projection Γ z) * model z) := by
  obtain ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,hC,hD⟩ := original_parabolic_model_frame Γ a ha
  refine ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,?_⟩
  intro K hK model
  refine ⟨?_,?_⟩
  · intro z
    have h := deck_conjugacy_class_tsum_cosets Γ a K z
    rw [hC] at h
    exact h.trans (tsum_congr (fun g => congrArg K (hD (g.out⁻¹ • z))))
  intro w hw t ht row hModel
  have hSame : (fun z : ℍ => w (OrbitSurface.projection Γ z) * K (dist z (a • z))) =
      fun z => w (OrbitSurface.projection Γ z) * model z := by
    funext z
    dsimp only [model]
    rw [hD]
  have hActual : IsFundamentalDomain (Subgroup.centralizer ({a} : Set Γ)) t volume := by
    rw [hC]
    exact ht
  obtain ⟨hInt,hEq⟩ := signed_deck_conjugacy_class_unfolding Γ a K hK w hw t hActual
    (hSame.symm ▸ hModel)
  exact ⟨hInt,hEq.trans (congrArg (fun f : ℍ → ℝ => ∫ z in t, f z) hSame)⟩

/-- A true original parabolic Green term unfolds onto its primitive
cyclic model. The original cutoff is retained in the model integral. -/
theorem original_parabolic_class_green_unfolding
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (ha : (a : SL(2, ℝ)).val.IsParabolic) (r : ℝ) (hr : 1 < r) :
    ∃ (P : SL(2, ℝ)) (δ : Γ) (q : ℝ) (m : ℕ),
      (q = 1 ∨ q = -1) ∧ 0 < m ∧ a = δ^m ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η^k ≠ δ) ∧
      (∀ y : ℍ, (δ : SL(2, ℝ)) • (P • y) = P • (q +ᵥ y)) ∧
      let K (u : ℝ) := (freeHyperbolicGreenProfile (r : ℂ) u).re
      let model (z : ℍ) :=
        let y := P⁻¹ • z
        K (dist y (((m : ℝ) * q) +ᵥ y))
      (∀ z : ℍ, (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}, K (dist z (d.val • z))) =
        ∑' g : Γ ⧸ Subgroup.zpowers δ, model (g.out⁻¹ • z)) ∧
      (∀ (w : OrbitSurface Γ → ℝ) (hw : Measurable w)
        (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.zpowers δ) t volume),
        let row (z : ℍ) := ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
          w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))
        IntegrableOn (fun z => w (OrbitSurface.projection Γ z) * model z) t →
          IntegrableOn row (OrbitSurface.fundamentalDomain Γ) ∧
          (∫ z in OrbitSurface.fundamentalDomain Γ, row z) =
            ∫ z in t, w (OrbitSurface.projection Γ z) * model z) := by
  obtain ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,hModel⟩ :=
    original_parabolic_class_model_unfolding Γ a ha
  refine ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,?_⟩
  exact hModel _ (Complex.continuous_re.measurable.comp
    (free_hyperbolic_green_profile_measurable r hr))

/-- The native cyclic model's own original measurable fundamental domain
is also a fundamental domain for the corresponding cyclic subgroup of Γ. -/
theorem original_cyclic_model_fundamentalDomain (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (δ : Γ) :
    let H := Subgroup.zpowers (δ : SL(2, ℝ))
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr δ.property
    let _ : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hH
    let _ : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hH
    IsFundamentalDomain (Subgroup.zpowers δ) (OrbitSurface.fundamentalDomain H) volume := by
  intro H hH hDisc hFree
  have hMap : (Subgroup.zpowers δ).map Γ.subtype = H := MonoidHom.map_zpowers _ _
  let e : Subgroup.zpowers δ ≃* H :=
    ((Subgroup.zpowers δ).equivMapOfInjective Γ.subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr hMap)
  have he (g : Subgroup.zpowers δ) (z : ℍ) : (e g) • z = g • z := rfl
  refine IsFundamentalDomain.mk' (OrbitSurface.measurable_fundamentalDomain H).nullMeasurableSet
    fun z => ?_
  obtain ⟨b,hb,hUnique⟩ := OrbitSurface.fundamentalDomain_existsUnique H z
  refine ⟨e.symm b,?_,?_⟩
  · simpa only [← he,e.apply_symm_apply] using hb
  · intro c hc
    apply e.injective
    rw [e.apply_symm_apply]
    apply hUnique (e c)
    rw [he]
    exact hc

set_option maxHeartbeats 750000 in
/-- The same actual primitive width-one model works for every real initial
Green profile. Original class integrability gives model integrability
on the unchanged physical cutoff and then the exact signed integral. -/
theorem original_parabolic_class_green_model_integrable_iff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (ha : (a : SL(2, ℝ)).val.IsParabolic) :
    ∃ (P : SL(2, ℝ)) (δ : Γ) (q : ℝ) (m : ℕ),
      (q = 1 ∨ q = -1) ∧ 0 < m ∧ a = δ^m ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η^k ≠ δ) ∧
      (∀ y : ℍ, (δ : SL(2, ℝ)) • (P • y) = P • (q +ᵥ y)) ∧
      ∀ (r : ℝ), 1 < r →
        ∀ (w : OrbitSurface Γ → ℝ), Measurable w →
          ∀ (t : Set ℍ), IsFundamentalDomain (Subgroup.zpowers δ) t volume →
          let K (u : ℝ) := (freeHyperbolicGreenProfile (r : ℂ) u).re
          let model (z : ℍ) :=
            let y := P⁻¹ • z
            w (OrbitSurface.projection Γ z) * K (dist y (((m : ℝ) * q) +ᵥ y))
          let row (z : ℍ) := ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
            w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))
          (IntegrableOn row (OrbitSurface.fundamentalDomain Γ) ↔ IntegrableOn model t) ∧
          (IntegrableOn row (OrbitSurface.fundamentalDomain Γ) →
            (∫ z in OrbitSurface.fundamentalDomain Γ, row z) = ∫ z in t, model z) := by
  obtain ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,hC,hD⟩ := original_parabolic_model_frame Γ a ha
  refine ⟨P,δ,q,m,hq,hm,hRoot,hPrim,hAct,?_⟩
  intro r hr w hw t ht K model row
  have hne : a ≠ 1 := by
    intro he
    rw [he] at ha
    exact ha.1 ⟨1, by simp⟩
  have hK : Measurable K := Complex.continuous_re.measurable.comp
    (free_hyperbolic_green_profile_measurable r hr)
  have hFull (z : ℍ) : Summable (fun b : Γ => K (dist z (b • z))) :=
    (actual_free_green_lift_abs_summable Γ r hr z z).of_norm_bounded
      (fun _ => Complex.abs_re_le_norm _)
  have hSum (z : ℍ) : Summable (fun d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹} =>
      K (dist z (d.val • z))) :=
    (hFull z).subtype _
  have hSame : (fun z : ℍ => w (OrbitSurface.projection Γ z) * K (dist z (a • z))) =
      model := by
    funext z
    dsimp only [model]
    rw [hD]
  have hActual : IsFundamentalDomain (Subgroup.centralizer ({a} : Set Γ)) t volume := by
    rw [hC]
    exact ht
  have hIff : IntegrableOn row (OrbitSurface.fundamentalDomain Γ) ↔ IntegrableOn model t := by
    rw [← hSame]
    exact signed_deck_conjugacy_class_integrable_iff Γ a hne K hK
      (fun u hu => free_hyperbolic_green_profile_re_nonneg r u hr hu) hSum w hw t hActual
  refine ⟨hIff,fun hRow => ?_⟩
  have hModel := hIff.mp hRow
  rw [← hSame] at hModel
  have hResults := signed_deck_conjugacy_class_unfolding Γ a K hK w hw t hActual hModel
  exact hResults.2.trans (congrArg (fun f : ℍ → ℝ => ∫ z in t, f z) hSame)

end WP.V5.Spectral.SchulzeExact
