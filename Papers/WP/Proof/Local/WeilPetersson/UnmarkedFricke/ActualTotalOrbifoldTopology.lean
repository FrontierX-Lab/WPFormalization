import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FirstCountableProperMarkingAction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeGlobalSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointOrbifoldChartRestriction

/-! The genuine first-countable marked space and proper marking action give
Hausdorff separation and finite-isotropy neighborhoods on the actual moduli
face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))
variable (M : GeometricMarkingGroup P)

/-- Fibres of the original total forgetful projection are precisely the
orbits of the same actual mapping-class action. -/
theorem actual_totalForgetMarking_eq_iff_orbit (x y : TotalMarkedClass P Z) :
    totalForgetMarking P Z x = totalForgetMarking P Z y ↔
      ∃ a : MappingClass P M, actualTotalMarkedMove P Z M a x = y := by
  let : M.inner.Normal := M.inner_normal
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  obtain ⟨τ,rfl⟩ := Quot.exists_rep y
  change totalModuliProjection P Z ρ = totalModuliProjection P Z τ ↔ _
  rw [totalModuliProjection_eq_iff]
  constructor
  · rintro ⟨hL,a,ha,c,hc⟩
    let b : M.geometricAut := ⟨a,(M.geometric_mem a).mpr ha⟩
    refine ⟨mappingClassOf P M b⁻¹,?_⟩
    rw [actualTotalMarkedMove_on_representatives]
    exact (totalMarkedClass_rep_eq_iff P Z _ _).mpr ⟨hL,c,hc⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective M.inner a
    change actualTotalMarkedMove P Z M (mappingClassOf P M b) (Quot.mk _ ρ) = Quot.mk _ τ at ha
    rw [actualTotalMarkedMove_on_representatives] at ha
    obtain ⟨hl,c,hc⟩ := (totalMarkedClass_rep_eq_iff P Z _ _).mp ha
    exact ⟨hl,(b⁻¹ : M.geometricAut).val,
      (M.geometric_mem _).mp (b⁻¹ : M.geometricAut).property,c,hc⟩

/-- A single global normalized pair makes the concrete total marked
quotient first countable in its existing topology. -/
theorem actual_totalMarkedFricke_firstCountableTopology :
    FirstCountableTopology (TotalMarkedClass P Z) := by
  obtain ⟨f,hf⟩ := exists_embedding_actual_totalMarkedFricke P Z
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : FirstCountableTopology (TotalRepresentation P Z) :=
    (Topology.IsEmbedding.subtypeVal : IsEmbedding
      (Subtype.val : TotalRepresentation P Z → LengthFace n Z × Representation R
          )).firstCountableTopology
  exact hf.firstCountableTopology

/-- Actual normalized representatives also give a countable basis on the
whole marked physical face. -/
theorem actual_totalMarkedFricke_secondCountableTopology :
    SecondCountableTopology (TotalMarkedClass P Z) := by
  obtain ⟨f,hf⟩ := exists_embedding_actual_totalMarkedFricke P Z
  let : PolishSpace (Representation R) := representation_polishSpace R
  let inc : TotalRepresentation P Z → LengthFace n Z × Representation R := Subtype.val
  let : SecondCountableTopology (TotalRepresentation P Z) :=
    (show IsEmbedding inc from Topology.IsEmbedding.subtypeVal).secondCountableTopology
  exact hf.secondCountableTopology

/-- The actual unmarked physical face is Hausdorff when its actual marked
action has finite compact transporters. -/
theorem actual_totalModuli_t2Space_of_proper_action
    (hProper : letI := actualTotalMarkedAction P Z M
      ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z)) :
    T2Space (TotalModuli P Z) := by
  let : MulAction (MappingClass P M) (TotalMarkedClass P Z) := actualTotalMarkedAction P Z M
  let : ContinuousConstSMul (MappingClass P M) (TotalMarkedClass P Z) :=
    ⟨continuous_actualTotalMarkedMove P Z M⟩
  let : ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z) := hProper
  let : T2Space (TotalMarkedClass P Z) := actual_totalMarkedFricke_t2Space P Z
  let : FirstCountableTopology (TotalMarkedClass P Z) :=
    actual_totalMarkedFricke_firstCountableTopology P Z
  refine ⟨fun x y hNe => ?_⟩
  obtain ⟨x₀,rfl⟩ := surjective_totalForgetMarking P Z x
  obtain ⟨y₀,rfl⟩ := surjective_totalForgetMarking P Z y
  obtain ⟨U,hU,V,hV,hSep⟩ :=
    firstCountable_proper_action_separates_transporters (K := MappingClass P M) x₀ y₀
  let q := totalForgetMarking P Z
  let A := q '' interior U
  let B := q '' interior V
  have hOpen := isOpenMap_totalForgetMarking P Z
  refine ⟨A,B,hOpen _ isOpen_interior,hOpen _ isOpen_interior,
    mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hU),
    mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hV),?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huq⟩ ⟨v,hv,hvq⟩
  obtain ⟨a,ha⟩ := (actual_totalForgetMarking_eq_iff_orbit P Z M u v).mp (huq.trans hvq.symm)
  have hDiff : a • x₀ ≠ y₀ := fun he =>
    hNe ((actual_totalForgetMarking_eq_iff_orbit P Z M x₀ y₀).mpr ⟨a,he⟩)
  exact (hSep a hDiff).le_bot ⟨⟨u,interior_subset hu,ha⟩,interior_subset hv⟩

/-- Stabilizer charts exist on the original marked space before choosing
any jointly anchored Fenchel–Nielsen coordinates. -/
theorem actual_total_marked_finite_isotropy_neighborhood
    (hProper : letI := actualTotalMarkedAction P Z M
      ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z))
    (x : TotalMarkedClass P Z) :
    letI := actualTotalMarkedAction P Z M
    ∃ U : Set (TotalMarkedClass P Z), IsOpen U ∧ x ∈ U ∧
      (∀ a : MulAction.stabilizer (MappingClass P M) x, (a.val • ·) '' U = U) ∧
      ∀ a : MappingClass P M, a • x ≠ x → Disjoint ((a • ·) '' U) U := by
  let : MulAction (MappingClass P M) (TotalMarkedClass P Z) := actualTotalMarkedAction P Z M
  let : ContinuousConstSMul (MappingClass P M) (TotalMarkedClass P Z) :=
    ⟨continuous_actualTotalMarkedMove P Z M⟩
  let : ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z) := hProper
  let : T2Space (TotalMarkedClass P Z) := actual_totalMarkedFricke_t2Space P Z
  let : FirstCountableTopology (TotalMarkedClass P Z) :=
    actual_totalMarkedFricke_firstCountableTopology P Z
  exact firstCountable_proper_action_invariant_chart x

/-- Each finite-isotropy marked neighborhood presents its own original
unmarked open image by the actual finite group orbit relation. -/
theorem exists_actual_totalModuli_finite_orbit_chart
    (hProper : letI := actualTotalMarkedAction P Z M
      ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z))
    (x : TotalMarkedClass P Z) :
    letI := actualTotalMarkedAction P Z M
    let H := MulAction.stabilizer (MappingClass P M) x
    ∃ U : Set (TotalMarkedClass P Z), IsOpen U ∧ x ∈ U ∧ Finite H ∧
      ∃ E : Quot (fun u v : U => ∃ a : H, a.val • u.val = v.val) ≃ₜ
        (totalForgetMarking P Z '' U),
        ∀ u : U, (E (Quot.mk _ u)).val = totalForgetMarking P Z u.val := by
  classical
  let : MulAction (MappingClass P M) (TotalMarkedClass P Z) := actualTotalMarkedAction P Z M
  let : ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z) := hProper
  let H := MulAction.stabilizer (MappingClass P M) x
  obtain ⟨U,hOpen,hX,_,hSep⟩ := actual_total_marked_finite_isotropy_neighborhood P Z M hProper x
  let q := totalForgetMarking P Z
  let t : U → q '' U := fun y => ⟨q y.val,mem_image_of_mem q y.property⟩
  let r (u v : U) : Prop := ∃ a : H, a.val • u.val = v.val
  have hEq (u v : U) : t u = t v ↔ r u v := by
    constructor
    · intro h
      have hVal : q u.val = q v.val := congrArg Subtype.val h
      obtain ⟨a,ha⟩ := (actual_totalForgetMarking_eq_iff_orbit P Z M u.val v.val).mp hVal
      have hc : a • x = x := by
        by_contra h
        exact (hSep a h).le_bot ⟨⟨u.val,u.property,ha⟩,v.property⟩
      exact ⟨⟨a,hc⟩,ha⟩
    · rintro ⟨a,ha⟩
      exact Subtype.ext ((actual_totalForgetMarking_eq_iff_orbit P Z M u.val v.val).mpr ⟨a.val,ha⟩)
  let b : Quot r → q '' U := Quot.lift t (fun u v huv => (hEq u v).mpr huv)
  have hInj : Injective b := by
    intro a z h
    obtain ⟨u,rfl⟩ := Quot.exists_rep a
    obtain ⟨v,rfl⟩ := Quot.exists_rep z
    exact Quot.sound ((hEq u v).mp h)
  have hSurj : Surjective b := by
    rintro ⟨_,y,hy,rfl⟩
    exact ⟨Quot.mk _ ⟨y,hy⟩,rfl⟩
  have hQ : IsQuotientMap (Quot.mk r) := isQuotientMap_quot_mk
  have hCont : Continuous b := hQ.continuous_iff.mpr
    (((continuous_totalForgetMarking P Z).comp continuous_subtype_val).subtype_mk _)
  have hTopen : IsOpenMap t := ((isOpenMap_totalForgetMarking P Z).domRestrict hOpen).codRestrict _
  have hBopen : IsOpenMap b := by
    intro V hV
    have he : b '' V = t '' ((Quot.mk r) ⁻¹' V) := by
      ext z
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨u,rfl⟩ := Quot.exists_rep a
        exact ⟨u,ha,rfl⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨Quot.mk _ u,hu,rfl⟩
    rw [he]
    exact hTopen _ (hV.preimage continuous_quot_mk)
  let E := (Equiv.ofBijective b ⟨hInj,hSurj⟩).toHomeomorphOfContinuousOpen hCont hBopen
  exact ⟨U,hOpen,hX,(ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype,E,fun _ => rfl⟩

end WP.V5.Local.BorderedSource
