import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootCuspCount
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Spectral.Cusps.CanonicalCofiniteAtlas

/-! Literal leaf frames and complete cusp labels on the same developed
finite quotient. The remaining oriented class can be prescribed. -/

noncomputable section
open Set Function
open scoped UpperHalfPlane MatrixGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativePantsCatalogue
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving.Cusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType

variable {t : FiniteTree} (D : DevelopingRealization (.inl t))
local notation "Γ" => actualGroup D.atlas D.holonomy
local notation "l" => finiteAtlasLift D.atlas D.holonomy
local instance : DiscreteTopology (l).group := lift_discrete (Deck Γ) l
local instance : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
local instance : IsCancelSMul (l).group ℍ := lift_free (Deck Γ) l

private def actualFiniteLeafFrame (v : OpeningFoldIndex t) : SL(2, ℝ) :=
  Quotient.out (D.atlas.chart v.val)

private theorem actualFiniteLeafFrame_projects (v : OpeningFoldIndex t) :
    (QuotientGroup.mk (actualFiniteLeafFrame D v) : PSL2) = D.atlas.chart v.val :=
  Quotient.out_eq _

private theorem actualFiniteLeafFrame_unit (v : OpeningFoldIndex t) :
    inFrame (actualFiniteLeafFrame D v) (actualFiniteLeafPrimitive D v).val = unipotent 1 ∨
      inFrame (actualFiniteLeafFrame D v) (actualFiniteLeafPrimitive D v).val = -unipotent 1 := by
  let B := actualFiniteLeafFrame D v
  let A : SL(2, ℝ) := (actualFiniteLeafPrimitive D v).val.val
  have hP : (QuotientGroup.mk A : PSL2) = foldGenerator D.atlas v.val := by
    rw [(l).projects]
    change ((l).equivalence ((l).equivalence.symm
      (actualFiniteLeafDeck D.atlas D.holonomy v)) : PSL2) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hC : (QuotientGroup.mk (B * leafTranslationSL * B⁻¹) : PSL2) =
      foldGenerator D.atlas v.val := by
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    simp only [B,actualFiniteLeafFrame_projects,foldGenerator,leafTranslation]
  have hFrame : inFrame B (B * leafTranslationSL * B⁻¹) = leafTranslationSL := by
    unfold inFrame
    group
  rcases sl_mk_eq_sign A _ (hP.trans hC.symm) with hh | hh
  · exact Or.inl (by change inFrame B A = _; rw [hh,hFrame]; rfl)
  · refine Or.inr ?_
    change B⁻¹ * A * B = _
    rw [hh,mul_neg,neg_mul]
    change -inFrame B (B * leafTranslationSL * B⁻¹) = _
    rw [hFrame]
    rfl

private theorem actualFiniteLeafCusp_not_surjective :
    ¬ Surjective (actualFiniteLeafCusp D ∘ actualFiniteRootLeafLabels t) := by
  let h := actual_finite_lifted_finite_area D
  let : Finite (ParabolicCuspClass (l).group) := finite_parabolicCuspClass (l).group h
  intro hS
  let E := Equiv.ofBijective (actualFiniteLeafCusp D ∘ actualFiniteRootLeafLabels t)
    ⟨(actual_finite_leaf_cusp_injective D).comp (actualFiniteRootLeafLabels t).injective,hS⟩
  have hC := Nat.card_congr E
  rw [Nat.card_fin] at hC
  change t.1.numLeaves + 1 = cuspNumber (l).group at hC
  rw [(actual_finite_BC_genus_and_cusp_number D).2] at hC
  omega

private theorem finiteCuspLastCases_injective {n : ℕ} {C : Type} (f : Fin n → C)
    (hf : Injective f) (c : C) (hc : ∀ i, f i ≠ c) :
    Injective (Fin.lastCases c f) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · intro h
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h
      exact (hc j h.symm).elim
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h
      simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h
      exact (hc i h).elim
    · intro h
      simp only [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (hf h)

/-- Assemble the original cusps from the literal leaf folds and any
positive width-one frame of the one distinct remaining class. -/
theorem exists_actual_finite_labelled_cusps_of_last_frame
    (a : primitiveParabolics (l).group) (A : SL(2, ℝ))
    (ha : ∀ v, actualFiniteLeafCusp D v ≠ Quotient.mk (parabolicCuspSetoid (l).group) a)
    (hA : inFrame A a.val = unipotent 1 ∨ inFrame A a.val = -unipotent 1) :
    ∃ C : LabelledCuspGeometry Γ (t.1.numLeaves + 2),
      (∀ j : Fin (t.1.numLeaves + 1), (C.peripheral.generator j.castSucc : PSL2) =
        foldGenerator D.atlas (actualFiniteRootLeafLabels t j).val) ∧
      C.atlas.scaling (C.labels (Fin.last (t.1.numLeaves + 1))) = A := by
  let h := actual_finite_lifted_finite_area D
  let : Finite (ParabolicCuspClass (l).group) := finite_parabolicCuspClass (l).group h
  let f := actualFiniteLeafCusp D ∘ actualFiniteRootLeafLabels t
  let μ := Quotient.mk (parabolicCuspSetoid (l).group) a
  let e : Fin (t.1.numLeaves + 2) ≃ ParabolicCuspClass (l).group :=
    Equiv.ofBijective (Fin.lastCases μ f) ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨finiteCuspLastCases_injective f
        ((actual_finite_leaf_cusp_injective D).comp (actualFiniteRootLeafLabels t).injective)
        μ (fun i => ha _),
        (Nat.card_fin _).trans (actual_finite_BC_genus_and_cusp_number D).2.symm⟩)
  let r : Fin (t.1.numLeaves + 2) → primitiveParabolics (l).group :=
    Fin.lastCases a (actualFiniteLeafPrimitive D ∘ actualFiniteRootLeafLabels t)
  let B : Fin (t.1.numLeaves + 2) → SL(2, ℝ) :=
    Fin.lastCases A (actualFiniteLeafFrame D ∘ actualFiniteRootLeafLabels t)
  have hr (i) : Quotient.mk (parabolicCuspSetoid (l).group) (r i) = e i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Quotient.mk _ (Fin.lastCases a _ (Fin.last _)) = Fin.lastCases μ f (Fin.last _)
      simp only [Fin.lastCases_last]
      rfl
    · change Quotient.mk _ (Fin.lastCases a _ j.castSucc) = Fin.lastCases μ f j.castSucc
      rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc]
      rfl
  have hB (i) : inFrame (B i) (r i).val = unipotent 1 ∨
      inFrame (B i) (r i).val = -unipotent 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [B,r,Fin.lastCases_last] using hA
    · simpa only [B,r,Fin.lastCases_castSucc,Function.comp_apply] using
        actualFiniteLeafFrame_unit D (actualFiniteRootLeafLabels t j)
  let H := cofiniteCuspAtlasOfUnitFrames (l).group h e r B hr hB
  obtain ⟨Q,hQ⟩ := exists_peripheralSystem_of_cusp_representatives Γ l _ e r hr
  let C : LabelledCuspGeometry Γ (t.1.numLeaves + 2) :=
    ⟨l,inferInstance,inferInstance,H,Equiv.refl _,Q,
      fun j => congrArg Subtype.val (hQ j)⟩
  refine ⟨C,?_,?_⟩
  swap
  · change Fin.lastCases A _ (Fin.last _) = A
    rw [Fin.lastCases_last]
  intro j
  change (Q.generator j.castSucc : PSL2) = _
  rw [hQ]
  have hRep : r j.castSucc = actualFiniteLeafPrimitive D (actualFiniteRootLeafLabels t j) := by
    simp only [r,Fin.lastCases_castSucc,Function.comp_apply]
  rw [hRep]
  change ((l).equivalence ((l).equivalence.symm (actualFiniteLeafDeck D.atlas D.holonomy
    (actualFiniteRootLeafLabels t j))) : PSL2) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem exists_actual_finite_labelled_cusps :
    ∃ C : LabelledCuspGeometry Γ (t.1.numLeaves + 2),
      ∀ j : Fin (t.1.numLeaves + 1), (C.peripheral.generator j.castSucc : PSL2) =
        foldGenerator D.atlas (actualFiniteRootLeafLabels t j).val := by
  classical
  have h := actualFiniteLeafCusp_not_surjective D
  rw [Surjective,not_forall] at h
  obtain ⟨c,hc⟩ := h
  obtain ⟨a,A,ha,hA⟩ := exists_unit_cusp_class_frame (l).group c
  have hDistinct (v : OpeningFoldIndex t) : actualFiniteLeafCusp D v ≠
      Quotient.mk (parabolicCuspSetoid (l).group) a := by
    rw [ha]
    intro hEq
    apply hc
    refine ⟨(actualFiniteRootLeafLabels t).symm v,?_⟩
    simpa using hEq
  obtain ⟨C,hC,_⟩ := exists_actual_finite_labelled_cusps_of_last_frame D a A hDistinct hA
  exact ⟨C,hC⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
