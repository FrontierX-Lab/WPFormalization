import Papers.WP.Proof.Local.WeilPetersson.MarkingQuotient
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PSLMarkingIsotopy

/-! The actual orientation- and label-preserving automorphisms of the
reference deck group, its inner quotient action, and the represented-group orbit dictionary. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (psl_smul_isotopicToIdentity)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

private theorem isotopicToIdentity_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) :
    IsotopicToIdentity (f.trans g) := by
  obtain ⟨F, hF₀, hF₁, hF, hFi⟩ := hf
  obtain ⟨G, hG₀, hG₁, hG, hGi⟩ := hg
  refine ⟨fun t => (F t).trans (G t), ?_, ?_, hG.comp (continuous_fst.prodMk hF),
    hFi.comp (continuous_fst.prodMk hGi)⟩
  · change (F ⟨0, by norm_num⟩).trans (G ⟨0, by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀, hG₀]
    rfl
  · change (F ⟨1, by norm_num⟩).trans (G ⟨1, by norm_num⟩) = f.trans g
    rw [hF₁, hG₁]

private theorem isotopicToIdentity_symm {f : ℍ ≃ₜ ℍ} (hf : IsotopicToIdentity f) :
    IsotopicToIdentity f.symm := by
  obtain ⟨F, hF₀, hF₁, hF, hFi⟩ := hf
  exact ⟨fun t => (F t).symm, congrArg Homeomorph.symm hF₀, congrArg Homeomorph.symm hF₁, hFi, hF⟩

theorem geometricMarkingChange_mul {a b : MulAut (Deck R.val)}
    (ha : GeometricMarkingChange P a) (hb : GeometricMarkingChange P b) :
    GeometricMarkingChange P (a * b) := by
  obtain ⟨hLabelA, f, hf, hEqA⟩ := ha
  obtain ⟨hLabelB, g, hg, hEqB⟩ := hb
  constructor
  · intro j
    obtain ⟨u, hu⟩ := hLabelA j
    obtain ⟨v, hv⟩ := hLabelB j
    use a v * u
    rw [MulAut.mul_apply, hv, map_mul, map_mul, map_inv, hu]
    group
  · refine ⟨g.trans f, isotopicToIdentity_trans hg hf, ?_⟩
    intro d z
    change f (g ((d : PSL2) • z)) = (a (b d) : PSL2) • f (g z)
    rw [hEqB, hEqA]

theorem geometricMarkingChange_inv {a : MulAut (Deck R.val)}
    (ha : GeometricMarkingChange P a) : GeometricMarkingChange P a⁻¹ := by
  obtain ⟨hLabel, f, hf, hEq⟩ := ha
  constructor
  · intro j
    obtain ⟨u, hu⟩ := hLabel j
    use (a.symm u)⁻¹
    apply a.injective
    change a (a.symm (P.generator j)) =
      a ((a.symm u)⁻¹ * P.generator j * ((a.symm u)⁻¹)⁻¹)
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hu]
    group
  · refine ⟨f.symm, isotopicToIdentity_symm hf, ?_⟩
    intro d z
    apply f.injective
    rw [f.apply_symm_apply, hEq, f.apply_symm_apply]
    exact congrArg (fun d : Deck R.val => (d : PSL2) • z) (a.apply_symm_apply d).symm

theorem geometricMarkingChange_conj (b : Deck R.val) :
    GeometricMarkingChange P (MulAut.conj b) := by
  refine ⟨fun j => ⟨b, MulAut.conj_apply b (P.generator j)⟩,
    Homeomorph.smul (b : PSL2), psl_smul_isotopicToIdentity (b : PSL2), ?_⟩
  intro d z
  change (b : PSL2) • ((d : PSL2) • z) =
    ((b * d * b⁻¹ : Deck R.val) : PSL2) • ((b : PSL2) • z)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]

private def geometricAutomorphisms : Subgroup (MulAut (Deck R.val)) where
  carrier := {a | GeometricMarkingChange P a}
  one_mem' := geometricMarkingChange_one P
  mul_mem' := geometricMarkingChange_mul P
  inv_mem' := geometricMarkingChange_inv P

private def innerAutomorphismHom : Deck R.val →* geometricAutomorphisms P :=
  (MulAut.conj (G := Deck R.val)).codRestrict (geometricAutomorphisms P)
    (geometricMarkingChange_conj P)

/-- The exact group required by the classical WP source, constructed from the
actual reference deck action and its given labelled oriented peripheral system. -/
def actualGeometricMarkingGroup : GeometricMarkingGroup P where
  geometricAut := geometricAutomorphisms P
  geometric_mem _ := Iff.rfl
  all_inner := geometricMarkingChange_conj P
  inner := (innerAutomorphismHom P).range
  inner_mem := by
    intro a
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨b, (congrArg Subtype.val hb).symm⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, Subtype.ext hb.symm⟩
  inner_normal := by
    constructor
    rintro a ⟨b, rfl⟩ c
    use c.val b
    apply Subtype.ext
    apply MulEquiv.ext
    intro d
    change MulAut.conj (c.val b) d = c.val (MulAut.conj b (c.val.symm d))
    simp only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- The reference action and oriented peripheral labels determine both
subgroups of any realization of the exact marking group interface. -/
theorem GeometricMarkingGroup.eq_actual (M : GeometricMarkingGroup P) :
    M = actualGeometricMarkingGroup P := by
  rcases M with ⟨A, hA, _, I, hI, _⟩
  have hAut : A = geometricAutomorphisms P := Subgroup.ext fun a => hA a
  subst A
  have hInner : I = (innerAutomorphismHom P).range :=
    Subgroup.ext fun a => (hI a).trans ((actualGeometricMarkingGroup P).inner_mem a).symm
  subst I
  rfl

/-- The actual orientation-compatible marking orbit is exactly conjugacy
of the represented deck groups with each oriented peripheral label fixed. -/
theorem actualOrbitDictionary : OrbitDictionary P := by
  intro ρ σ
  constructor
  · rintro ⟨a, ha, h, hσ⟩
    refine ⟨h, ?_, ?_⟩
    · intro d
      constructor
      · rintro ⟨b, rfl⟩
        refine ⟨a b, ?_⟩
        rw [hσ]
        group
      · rintro ⟨b, hb⟩
        obtain ⟨v, rfl⟩ := a.surjective b
        refine ⟨v, ?_⟩
        rw [hσ, hb]
        group
    · intro j
      obtain ⟨b, hb⟩ := ha.1 j
      refine ⟨b, ?_⟩
      rw [hσ, hb, map_mul, map_mul, map_inv]
  · rintro ⟨h, hRange, hLabels⟩
    have hMap : σ.val.hom.range.map (MulAut.conj h).toMonoidHom = ρ.val.hom.range := by
      apply Subgroup.ext
      intro d
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact (hRange v).mp hv
      · intro hd
        refine ⟨(MulAut.conj h).symm d, (hRange _).mpr ?_, (MulAut.conj h).apply_symm_apply d⟩
        change (MulAut.conj h) ((MulAut.conj h).symm d) ∈ ρ.val.hom.range
        rwa [MulEquiv.apply_symm_apply]
    let e : σ.val.hom.range ≃* ρ.val.hom.range :=
      ((MulAut.conj h).subgroupMap σ.val.hom.range).trans (MulEquiv.subgroupCongr hMap)
    let ρE : Deck R.val ≃* ρ.val.hom.range := MonoidHom.ofInjective ρ.property.faithful
    let σE : Deck R.val ≃* σ.val.hom.range := MonoidHom.ofInjective σ.property.faithful
    let a : MulAut (Deck R.val) := (σE.trans e).trans ρE.symm
    have hρ (b : Deck R.val) : ρ.val.hom (a b) = h * σ.val.hom b * h⁻¹ := by
      change (ρE (ρE.symm (e (σE b))) : PSL2) = _
      rw [ρE.apply_symm_apply] <;> rfl
    have hσ (b : Deck R.val) : σ.val.hom b = h⁻¹ * ρ.val.hom (a b) * h := by
      rw [hρ]
      group
    refine ⟨a, ⟨?_, ?_⟩, h, hσ⟩
    · intro j
      obtain ⟨b, hb⟩ := hLabels j
      refine ⟨b, ρ.property.faithful ?_⟩
      rw [hρ, hb, map_mul, map_mul, map_inv]
      group
    · obtain ⟨f, hf, hfEq⟩ := σ.property.marking
      obtain ⟨g, hg, hgEq⟩ := ρ.property.marking
      let H := Homeomorph.smul (α := ℍ) h
      refine ⟨(f.trans H).trans g.symm,
        isotopicToIdentity_trans (isotopicToIdentity_trans hf (psl_smul_isotopicToIdentity h))
          (isotopicToIdentity_symm hg), ?_⟩
      intro b z
      apply g.injective
      change g (g.symm (h • f ((b : PSL2) • z))) =
        g ((a b : PSL2) • g.symm (h • f z))
      rw [g.apply_symm_apply, hfEq, hgEq, g.apply_symm_apply, hρ]
      simp only [mul_smul, inv_smul_smul]

private theorem parabolic_of_geometricMarkingChange {a : MulAut (Deck R.val)}
    (ha : GeometricMarkingChange P a) (d : Deck R.val)
    (hd : IsParabolicPSL (d : PSL2)) : IsParabolicPSL (a d : PSL2) := by
  obtain ⟨j, c, k, hk, hEq⟩ := (P.complete d).mp hd
  obtain ⟨u, hu⟩ := ha.1 j
  apply (P.complete (a d)).mpr
  refine ⟨j, a c * u, k, hk, ?_⟩
  rw [hEq, map_mul, map_mul, map_inv, map_zpow, hu, conj_zpow]
  group

/-- Re-marking preserves the actual Fuchsian image and the full admissibility
conditions of its given representation. -/
theorem precompose_admissible (M : GeometricMarkingGroup P) (a : M.geometricAut)
    (ρ : MarkedRepresentation P) : Admissible P (precompose P a ρ) := by
  have hRange : (precompose P a ρ).hom.range = ρ.val.hom.range := by
    change (ρ.val.hom.comp a.val.symm.toMonoidHom).range = _
    have hTop : a.val.symm.toMonoidHom.range = ⊤ :=
      MonoidHom.range_eq_top.mpr a.val.symm.surjective
    rw [MonoidHom.range_comp, hTop, Subgroup.map_top]
  have hDiscrete : DiscreteTopology (precompose P a ρ).hom.range :=
    hRange.symm ▸ ρ.property.discrete
  have hTorsion : WP.V5.Local.TorsionFree (precompose P a ρ).hom.range :=
    hRange.symm ▸ ρ.property.torsionFree
  have hImage : representationImage R (precompose P a ρ) hDiscrete hTorsion =
      representationImage R ρ.val ρ.property.discrete ρ.property.torsionFree := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.toSubgroup_injective
    exact hRange
  have ha := (M.geometric_mem a.val).mp a.property
  have hInv := geometricMarkingChange_inv P ha
  refine ⟨ρ.property.faithful.comp a.val.symm.injective, hDiscrete, hTorsion,
    hImage.symm ▸ ρ.property.cofinite, ?_, ?_⟩
  · intro d
    change IsParabolicPSL (ρ.val.hom (a.val.symm d)) ↔ IsParabolicPSL (d : PSL2)
    rw [ρ.property.typePreserving]
    constructor
    · intro hd
      have h := parabolic_of_geometricMarkingChange P ha (a.val.symm d) hd
      simpa only [MulEquiv.apply_symm_apply] using h
    · exact parabolic_of_geometricMarkingChange P hInv d
  · obtain ⟨f, hf, hfEq⟩ := ρ.property.marking
    obtain ⟨g, hg, hgEq⟩ := hInv.2
    refine ⟨g.trans f, isotopicToIdentity_trans hg hf, ?_⟩
    intro d z
    change f (g ((d : PSL2) • z)) = ρ.val.hom (a.val.symm d) • f (g z)
    rw [hgEq, hfEq, MulAut.inv_apply]

variable (M : GeometricMarkingGroup P)

private def markedPrecompose (a : M.geometricAut) (ρ : MarkedRepresentation P) :
    MarkedRepresentation P :=
  ⟨precompose P a ρ, precompose_admissible P M a ρ⟩

private theorem markedPrecompose_conjugate (a : M.geometricAut)
    (ρ σ : MarkedRepresentation P) (h : RepresentationConjugate ρ.val σ.val) :
    RepresentationConjugate (markedPrecompose P M a ρ).val (markedPrecompose P M a σ).val := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun d => hu (a.val.symm d)⟩

private theorem continuous_markedPrecompose (a : M.geometricAut) :
    Continuous (markedPrecompose P M a) := by
  have hRawCoordinates : Continuous (fun ρ : Representation R =>
      fun d : Deck R.val => ρ.hom d) :=
    continuous_induced_dom
  have hCoordinates : Continuous (fun ρ : MarkedRepresentation P =>
      fun d : Deck R.val => ρ.val.hom d) :=
    hRawCoordinates.comp continuous_subtype_val
  unfold markedPrecompose
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous (fun ρ : MarkedRepresentation P => ρ.val.hom (a.val.symm d))
  exact (continuous_apply (a.val.symm d)).comp hCoordinates

private def geometricPrecomposition (a : M.geometricAut) : Function.End (MarkedClass P) :=
  Quot.map (markedPrecompose P M a) (markedPrecompose_conjugate P M a)

private theorem continuous_geometricPrecomposition (a : M.geometricAut) :
    Continuous (geometricPrecomposition P M a) := by
  exact continuous_quot_map (f := markedPrecompose P M a)
    (r := fun ρ σ : MarkedRepresentation P => RepresentationConjugate ρ.val σ.val)
    (r' := fun ρ σ : MarkedRepresentation P => RepresentationConjugate ρ.val σ.val)
    (markedPrecompose_conjugate P M a) (continuous_markedPrecompose P M a)

private def geometricPrecompositionHom : M.geometricAut →* Function.End (MarkedClass P) where
  toFun := geometricPrecomposition P M
  map_one' := by
    funext x
    induction x using Quot.ind with
    | _ ρ =>
      change toMarkedClass (markedPrecompose P M 1 ρ) = toMarkedClass ρ
      apply Quot.sound
      refine ⟨1, fun d => ?_⟩
      change ρ.val.hom d = 1⁻¹ * ρ.val.hom d * 1
      simp
  map_mul' a b := by
    funext x
    induction x using Quot.ind with
    | _ ρ =>
      change toMarkedClass (markedPrecompose P M (a * b) ρ) =
        toMarkedClass (markedPrecompose P M a (markedPrecompose P M b ρ))
      apply Quot.sound
      refine ⟨1, fun d => ?_⟩
      change ρ.val.hom (b.val.symm (a.val.symm d)) =
        1⁻¹ * ρ.val.hom (b.val.symm (a.val.symm d)) * 1
      simp

private theorem inner_acts_trivially : M.inner ≤ (geometricPrecompositionHom P M).ker := by
  intro a ha
  obtain ⟨b, hb⟩ := (M.inner_mem a).mp ha
  change geometricPrecomposition P M a = 1
  funext x
  induction x using Quot.ind with
  | _ ρ =>
    change toMarkedClass (markedPrecompose P M a ρ) = toMarkedClass ρ
    apply Quot.sound
    refine ⟨(ρ.val.hom b)⁻¹, fun d => ?_⟩
    change ρ.val.hom d =
      ((ρ.val.hom b)⁻¹)⁻¹ * ρ.val.hom (a.val.symm d) * (ρ.val.hom b)⁻¹
    rw [hb, MulAut.conj_symm_apply, map_mul, map_mul, map_inv]
    group

private def mappingClassPrecompositionHom : MappingClass P M →* Function.End (MarkedClass P) := by
  letI := M.inner_normal
  exact QuotientGroup.lift M.inner (geometricPrecompositionHom P M) (inner_acts_trivially P M)

private theorem mappingClassPrecompositionHom_mk (a : M.geometricAut) (x : MarkedClass P) :
    mappingClassPrecompositionHom P M (mappingClassOf P M a) x =
      geometricPrecomposition P M a x := rfl

private theorem mappingClassOf_surjective : Function.Surjective (mappingClassOf P M) := by
  let : M.inner.Normal := M.inner_normal
  exact QuotientGroup.mk'_surjective M.inner

private theorem markingOrbit_equivalence :
    Equivalence (MarkingOrbit (P := P)) := by
  constructor
  · intro ρ
    exact ⟨1, geometricMarkingChange_one P, 1, fun d => by simp⟩
  · rintro ρ σ ⟨a, ha, h, hEq⟩
    refine ⟨a⁻¹, geometricMarkingChange_inv P ha, h⁻¹, fun d => ?_⟩
    have hd : σ.val.hom (a⁻¹ d) = h⁻¹ * ρ.val.hom d * h := by
      simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using hEq (a⁻¹ d)
    rw [hd]
    group
  · rintro ρ σ τ ⟨a, ha, u, hu⟩ ⟨b, hb, v, hv⟩
    refine ⟨a * b, geometricMarkingChange_mul P ha hb, u * v, fun d => ?_⟩
    rw [hv, hu]
    change v⁻¹ * (u⁻¹ * ρ.val.hom (a (b d)) * u) * v =
      (u * v)⁻¹ * ρ.val.hom (a (b d)) * (u * v)
    group

/-- Equality in the actual unmarked quotient is oriented, labelled conjugacy
of the represented deck groups. -/
theorem toUnmarkedClass_eq_iff_labelledImageEquivalent (ρ σ : MarkedRepresentation P) :
    toUnmarkedClass ρ = toUnmarkedClass σ ↔ LabelledImageEquivalent P ρ σ := by
  refine (Iff.intro ?_ Quot.sound : toUnmarkedClass ρ = toUnmarkedClass σ ↔ MarkingOrbit ρ σ).trans
    (actualOrbitDictionary P ρ σ)
  intro h
  exact (markingOrbit_equivalence P).eqvGen_iff.mp (Quot.eqvGen_exact h)

private theorem mappingClassPrecomposition_fibres (x y : MarkedClass P) :
    forgetMarking P x = forgetMarking P y ↔
      ∃ a : MappingClass P M, mappingClassPrecompositionHom P M a x = y := by
  induction x using Quot.ind with
  | _ ρ =>
    induction y using Quot.ind with
    | _ σ =>
      change toUnmarkedClass ρ = toUnmarkedClass σ ↔
        ∃ a : MappingClass P M, mappingClassPrecompositionHom P M a (toMarkedClass ρ) =
          toMarkedClass σ
      constructor
      · intro h
        have hOrbit : MarkingOrbit ρ σ :=
          (markingOrbit_equivalence P).eqvGen_iff.mp (Quot.eqvGen_exact h)
        obtain ⟨a, ha, u, hu⟩ := hOrbit
        let A : M.geometricAut := ⟨a⁻¹, (M.geometric_mem _).mpr (geometricMarkingChange_inv P ha)⟩
        refine ⟨mappingClassOf P M A, ?_⟩
        rw [mappingClassPrecompositionHom_mk]
        change toMarkedClass (markedPrecompose P M A ρ) = toMarkedClass σ
        apply Quot.sound
        refine ⟨u, fun d => ?_⟩
        change σ.val.hom d = u⁻¹ * ρ.val.hom ((a⁻¹).symm d) * u
        exact hu d
      · rintro ⟨c, hc⟩
        obtain ⟨a, rfl⟩ := mappingClassOf_surjective P M c
        rw [mappingClassPrecompositionHom_mk] at hc
        change toMarkedClass (markedPrecompose P M a ρ) = toMarkedClass σ at hc
        have hOrbit : MarkingOrbit ρ (markedPrecompose P M a ρ) := by
          refine ⟨a.val⁻¹, geometricMarkingChange_inv P
            ((M.geometric_mem a.val).mp a.property), 1, fun d => ?_⟩
          change ρ.val.hom (a.val.symm d) = 1⁻¹ * ρ.val.hom (a.val.symm d) * 1
          simp
        have hPrecompose : toUnmarkedClass ρ = toUnmarkedClass (markedPrecompose P M a ρ) :=
          Quot.sound hOrbit
        exact hPrecompose.trans (congrArg (forgetMarking P) hc)

/-- The original mapping-class action on the marked Fuchsian quotient is
literal inverse precomposition. Its orbits are the full forgetting fibres. -/
def actualInversePrecompositionAction : InversePrecompositionAction P M where
  admissible := precompose_admissible P M
  action := MulAction.ofEndHom (mappingClassPrecompositionHom P M)
  on_representatives _ _ := rfl
  continuous := by
    intro c
    obtain ⟨a, rfl⟩ := mappingClassOf_surjective P M c
    change Continuous (fun x => mappingClassPrecompositionHom P M (mappingClassOf P M a) x)
    simpa only [mappingClassPrecompositionHom_mk] using continuous_geometricPrecomposition P M a
  orbit_fibres := mappingClassPrecomposition_fibres P M

private theorem mulAction_eq_of_smul_eq {G X : Type*} [Monoid G]
    (A B : MulAction G X) (h : A.smul = B.smul) : A = B := by
  cases A
  rename_i sa ha
  cases B
  rename_i sb hb
  cases sa
  rename_i ua ma
  cases sb
  rename_i ub mb
  cases ua
  rename_i a
  cases ub
  rename_i b
  change a = b at h
  subst b
  rfl

private theorem action_record_eq_of_mulAction_eq
    (C D : InversePrecompositionAction P M) (h : C.action = D.action) : C = D := by
  cases C
  cases D
  cases h
  rfl

/-- Every realization of the inverse-precomposition interface acts by the
same maps on the actual marked quotient. -/
theorem InversePrecompositionAction.eq_actual (C : InversePrecompositionAction P M) :
    C = actualInversePrecompositionAction P M := by
  let D := actualInversePrecompositionAction P M
  have hSame : C.action = D.action := by
    apply mulAction_eq_of_smul_eq
    funext a x
    obtain ⟨b, rfl⟩ := mappingClassOf_surjective P M a
    induction x using Quot.ind with
    | _ ρ =>
      change C.action.smul (mappingClassOf P M b) (toMarkedClass ρ) =
        D.action.smul (mappingClassOf P M b) (toMarkedClass ρ)
      rw [C.on_representatives, D.on_representatives]
  exact action_record_eq_of_mulAction_eq P M C D hSame

end WP.V5.Local.WPSource
