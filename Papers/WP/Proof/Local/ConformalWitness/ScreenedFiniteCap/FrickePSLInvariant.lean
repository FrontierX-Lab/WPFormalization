import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! Orientation-preserving changes of actual frames keep the same
geometric marking and the same compact Fricke class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.AreaRootedClasses WP.V5.Local.TupleIntegral WP.V5.Local.WindowGroup
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Stage1.CyclicUnfold
open WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibres WP.V5.Local.WPSource

private theorem physical_psl_parabolic_conj (c a : PSL2) :
    IsParabolicPSL (c*a*c⁻¹) ↔ IsParabolicPSL a := by
  have forward (q p : PSL2) (hp : IsParabolicPSL p) :
      IsParabolicPSL (q*p*q⁻¹) := by
    obtain ⟨A,hA,hP⟩ := hp
    have hNe : p ≠ 1 := by
      intro h
      obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
        ((QuotientGroup.eq_one_iff A).mp (hA.trans h))
      exact hP.1 ⟨r,hr⟩
    obtain ⟨Q,rfl⟩ := QuotientGroup.mk_surjective q
    have hn : (QuotientGroup.mk Q : PSL2)*p*(QuotientGroup.mk Q : PSL2)⁻¹ ≠ 1 := by
      intro h
      apply hNe
      apply (MulAut.conj (QuotientGroup.mk Q : PSL2)).injective
      simpa only [MulAut.conj_apply,map_one] using h
    apply primitive_trace_two_parabolic hn (Q*A*Q⁻¹)
    · rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hA]
    · rw [WP.Geometry.HyperbolicModel.Axial.trace_conjugate]
      exact matrix_parabolic_abs_trace A hP
  refine ⟨fun h => ?_, forward c a⟩
  have h' := forward c⁻¹ (c*a*c⁻¹) h
  rwa [show c⁻¹*(c*a*c⁻¹)*(c⁻¹)⁻¹ = a by group] at h'

private theorem marked_frame_isotopy {f : ℍ ≃ₜ ℍ} (hF : IsotopicToIdentity f) (c : PSL2) :
    IsotopicToIdentity (f.trans (Homeomorph.smul c)) := by
  obtain ⟨F,hF₀,hF₁,hFc,hFi⟩ := hF
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := psl_smul_isotopicToIdentity c
  refine ⟨(fun t => (F t).trans (G t)),?_,?_,?_,?_⟩
  · change (F ⟨0,by norm_num⟩).trans (G ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀,hG₀]
    rfl
  · change (F ⟨1,by norm_num⟩).trans (G ⟨1,by norm_num⟩) = f.trans (Homeomorph.smul c)
    rw [hF₁,hG₁]
  · change Continuous (fun p : IsotopyTime × ℍ => G p.1 (F p.1 p.2))
    exact hG.comp (continuous_fst.prodMk hFc)
  · change Continuous (fun p : IsotopyTime × ℍ => (F p.1).symm ((G p.1).symm p.2))
    exact hFi.comp (continuous_fst.prodMk hGi)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

theorem actual_fricke_postconjugates (ρ : TotalRepresentation S Z) (c : PSL2) :
    ∃ η : TotalRepresentation S Z,
      (Quot.mk (@TotalMarkingOrbit R n S Z) η : TotalModuli S Z) = Quot.mk _ ρ ∧
      (totalImageState S η).group = (totalImageState S ρ).group.map (MulAut.conj c).toMonoidHom ∧
      η.val.1 = ρ.val.1 ∧ ∀ b, η.val.2.hom b = c * ρ.val.2.hom b * c⁻¹ := by
  let Γ := BorderedWP.markedImage (⟨ρ.val.2,ρ.property⟩ :
    BorderedWP.MarkedRepresentation S ρ.val.1.val)
  let Δ := reframedSurface Γ c⁻¹
  let η : FN.Representation R := ⟨(MulAut.conj c).toMonoidHom.comp ρ.val.2.hom⟩
  have hMap : Γ.val.group.map (MulAut.conj c).toMonoidHom = Δ.val.group := by
    have h := reframed_group_map Γ c⁻¹
    rwa [inv_inv] at h
  have hRange : η.hom.range = Δ.val.group := by
    rw [← hMap]
    exact MonoidHom.range_comp _ _
  have hd : DiscreteTopology η.hom.range := hRange.symm ▸ Δ.property.1
  have hf : WP.V5.Local.TorsionFree η.hom.range := hRange.symm ▸ Δ.property.2
  have hη (a : Deck R.val) : η.hom a = c*ρ.val.2.hom a*c⁻¹ := rfl
  have he : representationImage R η hd hf = Δ := by
    apply Subtype.ext
    exact states_eq_of_groups_eq _ _ hRange
  have hArea : convexCoreArea Γ = convexCoreArea Δ := by
    have hm := conjugatePoint_measurePreserving Γ Δ c hMap
      (quotientGeometrySpecification Γ) (quotientGeometrySpecification Δ)
    have hPre : conjugatePoint Γ Δ c hMap ⁻¹' convexCoreRegion Δ = convexCoreRegion Γ :=
      Set.ext fun x => (conjugate_mem_coreRegion Γ Δ c hMap x).symm
    have h := hm.measure_preimage (measurableSet_convexCoreRegion Δ).nullMeasurableSet
    rwa [hPre] at h
  have hCore : coreDomain η.hom.range = (fun z : ℍ => c • z) '' coreDomain ρ.val.2.hom.range := by
    rw [hRange]
    exact conjugate_coreDomain Γ Δ c hMap
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul c
  have hAdm : MixedAdmissible S ρ.val.1.val η := by
    refine ⟨ρ.property.nonnegative, (MulAut.conj c).injective.comp ρ.property.faithful,
      hd,hf,?_,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨f,hf,hAct⟩ := ρ.property.marking
      refine ⟨f.trans e,marked_frame_isotopy hf c,fun a z=>?_⟩
      change c • f ((a : PSL2) • z) = η.hom a • (c • f z)
      rw [hAct,hη]
      simp only [mul_smul,inv_smul_smul]
    · intro b
      rw [hη,physical_psl_parabolic_conj]
      exact ρ.property.cusps b
    · intro i h
      rw [hη]
      exact isAxial_conjugate c _ (ρ.property.boundary_axial i h)
    · intro i h
      rw [hη,physicalLength,conjugate_displacement_range]
      exact ρ.property.boundary_length i h
    · intro i h
      rw [hη,conjugate_axisSet,hCore]
      change e '' axisSet (ρ.val.2.hom (S.generator i)) ⊆ frontier (e '' coreDomain ρ.val.2.hom.range)
      rw [←e.image_frontier]
      exact image_mono (ρ.property.boundary_frontier i h)
    · rw [hCore]
      change (interior (e '' coreDomain ρ.val.2.hom.range)).Nonempty
      rw [←e.image_interior]
      exact ρ.property.core_interior_nonempty.image _
    · rw [he,←hArea]
      exact ρ.property.core_finite
  let v : TotalRepresentation S Z := ⟨(ρ.val.1,η),hAdm⟩
  refine ⟨v,?_,?_,rfl,hη⟩
  · symm
    apply Quot.sound
    refine ⟨rfl,1,geometricMarkingChange_one S,c⁻¹,?_⟩
    intro a
    change η.hom a = (c⁻¹)⁻¹*ρ.val.2.hom a*c⁻¹
    rw [inv_inv,hη]
  · change η.hom.range = Γ.val.group.map (MulAut.conj c).toMonoidHom
    rw [hMap]
    exact hRange

/-- A purely orientation-preserving reframe of an actual cap stays in
its original Fricke screen, for every subset of the original quotient. -/
theorem groupInFrickeScreen_reframed_iff (Γ : SurfaceGroup) (g : PSL2) :
    groupInFrickeScreen S Z σ (reframedSurface Γ g) ↔ groupInFrickeScreen S Z σ Γ := by
  have h (K : SurfaceGroup) (k : PSL2) (hK : groupInFrickeScreen S Z σ K) :
      groupInFrickeScreen S Z σ (reframedSurface K k) := by
    obtain ⟨ρ,hσ,hState⟩ := hK
    obtain ⟨η,hMod,hGroup,_,_⟩ := actual_fricke_postconjugates S Z ρ k⁻¹
    rw [hState,reframed_group_map K k] at hGroup
    exact ⟨η,hMod.symm ▸ hσ,states_eq_of_groups_eq _ _ hGroup⟩
  refine ⟨fun hG => ?_,h Γ g⟩
  have hb : reframedSurface (reframedSurface Γ g) g⁻¹ = Γ := by
    apply Subtype.ext
    apply states_eq_of_groups_eq
    ext a
    simp only [mem_reframedSurface,inv_inv]
    rw [show g*(g⁻¹*a*g)*g⁻¹ = a by group]
  exact hb ▸ h _ _ hG

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
