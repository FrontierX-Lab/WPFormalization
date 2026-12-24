import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.AxialPairUpperEntry
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkedFrickeLocalSection
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.CompactHolonomyLifts
import Papers.WP.Proof.Local.T0.PSLCyclicCentralizer
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Every actual marked Fricke point has a genuine local representative
section, giving compact sets of raw holonomies above compact marked sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Local.CoreCover
open WP.V5.RootedHolonomy.PositiveFrame

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

/-- In each original marked Fricke representation two actual oriented axial
deck words can be chosen whose represented actions do not commute. -/
theorem actual_marked_fricke_noncommuting_axial_pair (ρ : MarkedRepresentation P L) :
    ∃ a b : Deck R.val, IsAxial (ρ.val.hom a) ∧ IsAxial (ρ.val.hom b) ∧
      ¬ Commute (ρ.val.hom a) (ρ.val.hom b) := by
  let Γ := ρ.val.hom.range
  let : DiscreteTopology Γ := ρ.property.discrete
  let : IsCancelSMul Γ ℍ := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ ρ.property.torsionFree
  have hAx : (axialUnion Γ).Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    have hSub := hull_minimal (axialUnion Γ) ∅ isClosed_empty
      (by intro x hx y t ht; exact ht.elim) (he ▸ Subset.rfl)
    obtain ⟨z,hz⟩ := ρ.property.core_interior_nonempty
    exact hSub (interior_subset hz)
  obtain ⟨z,hz⟩ := hAx
  obtain ⟨g,hg⟩ := mem_iUnion.mp hz
  obtain ⟨ha,hz⟩ := mem_iUnion.mp hg
  obtain ⟨a,haEq⟩ := g.property
  have ha : IsAxial (ρ.val.hom a) := haEq.symm ▸ ha
  have haOne : ρ.val.hom a ≠ 1 := by
    intro h
    obtain ⟨f,hf,l,hl,hF⟩ := ha
    have he := hF 0
    rw [h,one_smul,zero_add] at he
    have hh := hf.injective he
    linarith only [hh,hl]
  have hAm : ρ.val.hom a ∈ Γ := ⟨a,rfl⟩
  have hNC : ¬ IsCyclic Γ := by
    intro h
    let : IsCyclic Γ := h
    exact deck_not_isCyclic_of_finite_area R.val R.property.2
      (isCyclic_of_injective (MonoidHom.ofInjective ρ.property.faithful).toMonoidHom
        (MonoidHom.ofInjective ρ.property.faithful).injective)
  have hMove : ∃ t : Deck R.val, ¬ Commute (ρ.val.hom a) (ρ.val.hom t) := by
    by_contra! h
    obtain ⟨d,_,_,hCent⟩ := exists_cyclic_centralizer Γ (ρ.val.hom a) hAm haOne
    have hSub (x : Γ) : x.val ∈ Subgroup.zpowers d := by
      obtain ⟨w,hw⟩ := x.property
      exact (hCent x.val x.property).mp (hw ▸ h w)
    let f : Γ →* Subgroup.zpowers d :=
      { toFun := fun x => ⟨x.val,hSub x⟩
        map_one' := rfl
        map_mul' _ _ := rfl }
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun g : Subgroup.zpowers d => (g : PSL2)) hxy
    exact hNC (isCyclic_of_injective f hf)
  obtain ⟨t,ht⟩ := hMove
  let b := t * a * t⁻¹
  have hb : ρ.val.hom b = ρ.val.hom t * ρ.val.hom a * (ρ.val.hom t)⁻¹ := by simp [b]
  refine ⟨a,b,ha,hb.symm ▸ SupportConjugation.isAxial_conjugate (ρ.val.hom t) _ ha,?_⟩
  intro h
  rw [hb] at h
  exact ht (commute_of_commute_conjugate Γ (ρ.val.hom a) (ρ.val.hom t) hAm haOne ⟨t,rfl⟩ h)

/-- Every prescribed original noncommuting axial pair has the genuine
unit-upper-entry normalization in its same marked class. -/
theorem actual_marked_fricke_normalize_given_axial_pair (ρ : MarkedRepresentation P L)
    (a b : Deck R.val) (ha : IsAxial (ρ.val.hom a)) (hb : IsAxial (ρ.val.hom b))
    (hNon : ¬ Commute (ρ.val.hom a) (ρ.val.hom b)) :
    ∃ σ : MarkedRepresentation P L,
      toMarkedClass σ = toMarkedClass ρ ∧ ActualMarkedFrickePairNormalized a b σ := by
  obtain ⟨Q,_,hF⟩ := actual_axial_frame_continuous_locally
    (A := fun _ : Unit => ρ.val.hom a) (s₀ := ()) continuousAt_const ha
  obtain ⟨l,hl,hA⟩ := hF.self_of_nhds
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  let ρ' := markedFrickeConjugate (q (Q ()))⁻¹ ρ
  have hA' : ρ'.val.hom a = q (D l) := by
    change ρ.val.hom a = q (Q ()) * q (D l) * (q (Q ()))⁻¹ at hA
    dsimp only [ρ']
    rw [markedFrickeConjugate_hom,hA]
    group
  have hB' : IsAxial (ρ'.val.hom b) := by
    dsimp only [ρ']
    rw [markedFrickeConjugate_hom]
    exact SupportConjugation.isAxial_conjugate _ _ hb
  have hNo' : ¬ Commute (ρ'.val.hom a) (ρ'.val.hom b) := by
    intro h
    apply hNon
    change ρ.val.hom a * ρ.val.hom b = ρ.val.hom b * ρ.val.hom a
    let φ := MulAut.conj (q (Q ()))⁻¹
    apply φ.injective
    have hMap (w : Deck R.val) : φ (ρ.val.hom w) = ρ'.val.hom w := by
      rw [show ρ' = markedFrickeConjugate (q (Q ()))⁻¹ ρ from rfl,markedFrickeConjugate_hom]
      rfl
    simpa only [map_mul,hMap] using h.eq
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (ρ'.val.hom b)
  have hBClass : q B = ρ'.val.hom b := hB
  have hBAx : IsAxial (B : PSL2) := by
    change IsAxial (q B)
    rwa [hBClass]
  have hBTrace : 2 < |Matrix.trace B.val| := (isAxial_mk_iff B).mp hBAx
  let B' := if 0 < Matrix.trace B.val then B else -B
  have hB'Class : q B' = ρ'.val.hom b := by
    by_cases hp : 0 < Matrix.trace B.val
    · simpa only [B',ite_eq_left hp] using hBClass
    · have hNeg : q (-B) = q B := projective_class_neg_eq B
      simpa only [B',ite_eq_right hp] using hNeg.trans hBClass
  have hB'Trace : 2 ≤ Matrix.trace B'.val := by
    by_cases hp : 0 < Matrix.trace B.val
    · simpa only [B',ite_eq_left hp,abs_of_pos hp] using hBTrace.le
    · simpa only [B',ite_eq_right hp,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,
        abs_of_nonpos (le_of_not_gt hp)] using hBTrace.le
  let Γ := ρ'.val.hom.range
  let : DiscreteTopology Γ := ρ'.property.discrete
  have hUpper : B' 0 1 ≠ 0 := actual_discrete_axial_pair_upper_ne_zero Γ l hl B'
    ⟨a,hA'⟩ ⟨b,hB'Class.symm⟩ hB'Trace (by
      change ¬ Commute (q (D l)) (q B')
      rwa [← hA',hB'Class])
  let A₁ (_ : Unit) := ρ'.val.hom a
  let B₁ (_ : Unit) := ρ'.val.hom b
  let E (_ : Unit) : SL(2, ℝ) := 1
  let V (_ : Unit) := B'
  have hAFrame : ρ'.val.hom a = (D l : PSL2) := hA'
  have hAx₁ : ∀ᶠ s in 𝓝 (()), ∃ m : ℝ, 0 < m ∧
      A₁ s = (E s : PSL2) * (D m : PSL2) * (E s : PSL2)⁻¹ :=
    Eventually.of_forall fun _ => ⟨l,hl,by simpa [A₁,E] using hAFrame⟩
  have hB₁ : ∀ᶠ s in 𝓝 (()), (V s : PSL2) = B₁ s := Eventually.of_forall fun _ => hB'Class
  obtain ⟨F,_,hFrame⟩ := normalize_actual_fricke_pair_locally () A₁ B₁ E V
    continuousAt_const continuousAt_const hAx₁ hB₁ (by simpa [E,V] using hUpper)
  obtain ⟨m,N,hm,hN,hFA,hFB⟩ := hFrame.self_of_nhds
  let σ := markedFrickeConjugate (q (F ()))⁻¹ ρ'
  refine ⟨σ,(toMarkedClass_markedFrickeConjugate _ ρ').trans
      (toMarkedClass_markedFrickeConjugate _ ρ),m,N,hm,hN,?_,?_⟩
  · change ρ'.val.hom a = q (F ()) * q (D m) * (q (F ()))⁻¹ at hFA
    change (markedFrickeConjugate (q (F ()))⁻¹ ρ').val.hom a = q (D m)
    rw [markedFrickeConjugate_hom,hFA]
    group
  · change ρ'.val.hom b = q (F ()) * q N * (q (F ()))⁻¹ at hFB
    change (markedFrickeConjugate (q (F ()))⁻¹ ρ').val.hom b = q N
    rw [markedFrickeConjugate_hom,hFB]
    group

/-- The original noncommuting axial pair can be placed in the genuine
unit-upper-entry normalization on its same original marked class. -/
theorem actual_marked_fricke_normalized_pair_exists (ρ : MarkedRepresentation P L) :
    ∃ a b : Deck R.val, IsAxial (ρ.val.hom b) ∧
      ∃ σ : MarkedRepresentation P L, toMarkedClass σ = toMarkedClass ρ ∧
        ActualMarkedFrickePairNormalized a b σ := by
  obtain ⟨a,b,ha,hb,hNon⟩ := actual_marked_fricke_noncommuting_axial_pair ρ
  obtain ⟨σ,hσ,hN⟩ := actual_marked_fricke_normalize_given_axial_pair ρ a b ha hb hNon
  exact ⟨a,b,hb,σ,hσ,hN⟩

/-- A compact original fixed-boundary marked Fricke set is covered by the
image of one compact set of actual raw geometric holonomies. -/
theorem exists_compact_actual_marked_fricke_lift {g : ℕ}
    {D₀ : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D₀ L)
    (K : Set (MarkedClass P L)) (hK : IsCompact K) :
    ∃ A : Set (MarkedRepresentation P L), IsCompact A ∧ K ⊆ BorderedWP.toMarkedClass '' A := by
  let : RegularSpace (MarkedClass P L) := F.chart.isEmbedding.regularSpace
  apply exists_compact_representatives_of_local_sections BorderedWP.toMarkedClass ?_ K hK
  intro x
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
  obtain ⟨a,b,hb,hNorm⟩ := actual_marked_fricke_normalized_pair_exists ρ
  exact actual_marked_fricke_local_section_of_normalized_pair ρ a b hb hNorm

end WP.V5.Local.BorderedSource
