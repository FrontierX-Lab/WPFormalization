import Papers.WP.Proof.Local.WeilPetersson.RawFricke.AnalyticGeometricMarking
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.StandardBorelReduction
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration

/-! On a Borel locus with an oriented realization of each image, the
non-geometric markings are obtained by the fixed countable family of
non-geometric reference changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation

private theorem isotopy_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) :
    IsotopicToIdentity (f.trans g) := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := hg
  refine ⟨fun t => (F t).trans (G t),?_,?_, hG.comp (continuous_fst.prodMk hF),
    hFi.comp (continuous_fst.prodMk hGi)⟩
  · change (F ⟨0,by norm_num⟩).trans (G ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀,hG₀]
    rfl
  · change (F ⟨1,by norm_num⟩).trans (G ⟨1,by norm_num⟩) = f.trans g
    rw [hF₁,hG₁]

private theorem isotopy_symm {f : ℍ ≃ₜ ℍ} (hf : IsotopicToIdentity f) :
    IsotopicToIdentity f.symm := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  exact ⟨fun t => (F t).symm,congrArg Homeomorph.symm hF₀,congrArg Homeomorph.symm hF₁,hFi,hF⟩

variable (R : CofiniteSurfaceGroup)

private def sourcePrecompose (a : MulAut (Deck R.val)) (rho : Representation R) : Representation R :=
  ⟨rho.hom.comp a.toMonoidHom⟩

private theorem continuous_sourcePrecompose (a : MulAut (Deck R.val)) :
    Continuous (sourcePrecompose R a) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi (fun b => continuous_representation_evaluation R (a b))

private theorem sourcePrecompose_symm (a : MulAut (Deck R.val)) (rho : Representation R) :
    sourcePrecompose R a.symm (sourcePrecompose R a rho) = rho := by
  cases rho with
  | mk h =>
    apply congrArg Representation.mk
    apply MonoidHom.ext
    intro b
    change h (a (a.symm b)) = h b
    rw [a.apply_symm_apply]

private def IsGeometricSourceChange (a : MulAut (Deck R.val)) : Prop :=
  ∃ f : ℍ ≃ₜ ℍ, IsotopicToIdentity f ∧
    ∀ (b : Deck R.val) (z : ℍ), f ((b : PSL2) • z) = (a b : PSL2) • f z

private theorem hasMarking_precompose_iff (rho : Representation R) (hρ : HasGeometricMarking R rho)
    (a : MulAut (Deck R.val)) :
    HasGeometricMarking R (sourcePrecompose R a rho) ↔ IsGeometricSourceChange R a := by
  obtain ⟨H,hIso,hH⟩ := hρ
  constructor
  · rintro ⟨F,hFiso,hF⟩
    refine ⟨F.trans H.symm,isotopy_trans hFiso (isotopy_symm hIso),?_⟩
    intro b z
    change H.symm (F ((b : PSL2) • z)) = (a b : PSL2) • H.symm (F z)
    apply H.injective
    rw [H.apply_symm_apply,hF,hH,H.apply_symm_apply]
    rfl
  · rintro ⟨F,hFiso,hF⟩
    refine ⟨F.trans H,isotopy_trans hFiso hIso,?_⟩
    intro b z
    change H (F ((b : PSL2) • z)) = rho.hom (a b) • H (F z)
    rw [hF,hH]

theorem countable_source_automorphisms : Countable (MulAut (Deck R.val)) := by
  have hFG := WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    R.val R.property.2
  let : Group.FG (Deck R.val) := (Group.fg_iff_subgroup_fg _).mpr hFG
  obtain ⟨s,hs,hfin⟩ := Group.fg_iff.mp (show Group.FG (Deck R.val) from inferInstance)
  let : Finite s := hfin.to_subtype
  have hInj : Injective (fun (a : MulAut (Deck R.val)) (b : s) => a b.val) := by
    intro a b h
    have h' : a.toMonoidHom = b.toMonoidHom := MonoidHom.eq_of_eqOn_dense hs
      (fun x hx => congrFun h ⟨x,hx⟩)
    apply MulEquiv.ext
    intro x
    exact congrArg (fun u : Deck R.val →* Deck R.val => u x) h'
  exact hInj.countable

private theorem exists_precompose_of_equal_image (rho sigma : Representation R)
    (hρ : Injective rho.hom) (hσ : Injective sigma.hom)
    (h : rho.hom.range = sigma.hom.range) :
    ∃ a : MulAut (Deck R.val), sourcePrecompose R a sigma = rho := by
  let u := MulEquiv.ofBijective rho.hom.rangeRestrict
    ⟨fun _ _ he => hρ (congrArg Subtype.val he),rho.hom.rangeRestrict_surjective⟩
  let v := MulEquiv.ofBijective sigma.hom.rangeRestrict
    ⟨fun _ _ he => hσ (congrArg Subtype.val he),sigma.hom.rangeRestrict_surjective⟩
  let a := u.trans ((MulEquiv.subgroupCongr h).trans v.symm)
  refine ⟨a,?_⟩
  have hHom : (sourcePrecompose R a sigma).hom = rho.hom := by
    apply MonoidHom.ext
    intro b
    have he := congrArg Subtype.val (v.apply_symm_apply ((MulEquiv.subgroupCongr h) (u b)))
    exact he
  cases rho
  cases sigma
  exact congrArg Representation.mk hHom

theorem analytic_inter_representation {s t : Set (Representation R)}
    (hs : AnalyticSet s) (ht : AnalyticSet t) : AnalyticSet (s ∩ t) := by
  let : PolishSpace (Representation R) := representation_polishSpace R
  let v (b : Bool) := if b then t else s
  have hv (b : Bool) : AnalyticSet (v b) := by
    cases b
    · exact hs
    · exact ht
  have h : (⋂ b, v b) = s ∩ t := by
    ext x
    simp only [Set.mem_iInter,Set.mem_inter_iff]
    refine ⟨fun h => ⟨h false,h true⟩,fun h b => ?_⟩
    cases b
    · exact h.1
    · exact h.2
  exact h ▸ AnalyticSet.iInter hv

/-- A Borel collection of faithful representations with a genuinely
oriented realization of each image has a Borel geometric marking locus,
regardless of which reference words its particular members use. -/
theorem measurableSet_hasGeometricMarking_on_saturated
    (B : Set (Representation R)) (hB : MeasurableSet B)
    (hFaithful : ∀ rho ∈ B, Injective rho.hom)
    (hSaturates : ∀ rho ∈ B, ∃ sigma : Representation R,
      Injective sigma.hom ∧ rho.hom.range = sigma.hom.range ∧ HasGeometricMarking R sigma) :
    MeasurableSet (B ∩ {rho : Representation R | HasGeometricMarking R rho}) := by
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : Countable (MulAut (Deck R.val)) := countable_source_automorphisms R
  let A := {rho : Representation R | HasGeometricMarking R rho}
  let T := {a : MulAut (Deck R.val) // ¬IsGeometricSourceChange R a}
  have hA : AnalyticSet A := analyticSet_hasGeometricMarking R
  have hSplit : B ∩ Aᶜ = B ∩ ⋃ a : T, sourcePrecompose R a.val.symm ⁻¹' A := by
    ext rho
    constructor
    · rintro ⟨hB,hNo⟩
      obtain ⟨sigma,hσ,hImage,hGeo⟩ := hSaturates rho hB
      obtain ⟨a,ha⟩ := exists_precompose_of_equal_image R rho sigma (hFaithful rho hB) hσ hImage
      have hBad : ¬IsGeometricSourceChange R a := by
        intro hgood
        exact hNo (ha ▸ (hasMarking_precompose_iff R sigma hGeo a).mpr hgood)
      refine ⟨hB,mem_iUnion.mpr ⟨⟨a,hBad⟩,?_⟩⟩
      change HasGeometricMarking R (sourcePrecompose R a.symm rho)
      rw [←ha,sourcePrecompose_symm]
      exact hGeo
    · rintro ⟨hB,hAlt⟩
      obtain ⟨a,ha⟩ := mem_iUnion.mp hAlt
      refine ⟨hB,?_⟩
      intro hρ
      let sigma := sourcePrecompose R a.val.symm rho
      have hσ : HasGeometricMarking R sigma := ha
      have hBack : sourcePrecompose R a.val sigma = rho :=
        sourcePrecompose_symm R a.val.symm rho
      exact a.property ((hasMarking_precompose_iff R sigma hσ a.val).mp (hBack.symm ▸ hρ))
  have hPos := analytic_inter_representation R hB.analyticSet hA
  have hNeg : AnalyticSet (B ∩ Aᶜ) := by
    rw [hSplit]
    exact analytic_inter_representation R hB.analyticSet
      (AnalyticSet.iUnion fun a : T => hA.preimage (continuous_sourcePrecompose R a.val.symm))
  have hd : Disjoint (B ∩ A) (B ∩ Aᶜ) :=
    Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
  obtain ⟨C,hPosC,hNegC,hC⟩ := hPos.measurablySeparable hNeg hd
  have hEq : B ∩ A = B ∩ C := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨hx.1,hPosC hx⟩
    · rintro x ⟨hxB,hxC⟩
      refine ⟨hxB,?_⟩
      by_contra hxA
      exact disjoint_left.mp hNegC ⟨hxB,hxA⟩ hxC
  rw [hEq]
  exact hB.inter hC

open WP.V5.Local.BorderedWP

/-- The exact raw Fricke face is standard Borel once a Borel, saturated
image criterion captures all genuinely marked members of its other
actual constraints. No realization of a specified abstract automorphism
is required for this reduction. -/
theorem actual_totalRepresentation_standardBorel_of_saturated
    {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))
    (B : Set (Representation R)) (hB : MeasurableSet B)
    (hFaithful : ∀ rho ∈ B, Injective rho.hom)
    (hSaturates : ∀ rho ∈ B, ∃ sigma : Representation R,
      Injective sigma.hom ∧ rho.hom.range = sigma.hom.range ∧ HasGeometricMarking R sigma)
    (hNecessary : ∀ x ∈ actualMixedBorelConstraints P Z, HasGeometricMarking R x.2 → x.2 ∈ B) :
    @StandardBorelSpace (TotalRepresentation P Z) (borel (TotalRepresentation P Z)) := by
  have hG := measurableSet_hasGeometricMarking_on_saturated R B hB hFaithful hSaturates
  apply actual_totalRepresentation_standardBorel_of_marking P Z
  have hEq : {x : LengthFace n Z × Representation R |
      x ∈ actualMixedBorelConstraints P Z → HasGeometricMarking R x.2} =
      (actualMixedBorelConstraints P Z)ᶜ ∪
      Prod.snd ⁻¹' (B ∩ {rho : Representation R | HasGeometricMarking R rho}) := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ actualMixedBorelConstraints P Z
      · exact Or.inr ⟨hNecessary x hx (h hx),h hx⟩
      · exact Or.inl hx
    · rintro (h | h) hx
      · exact False.elim (h hx)
      · exact h.2
  rw [hEq]
  exact (measurableSet_actualMixedBorelConstraints P Z).compl.union (hG.preimage measurable_snd)

end WP.V5.Local.BorderedSource
