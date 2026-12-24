import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ChamberTwistCalibration

/-! Oriented peripheral changes act on the actual joint marked quotient
over each entire mixed external-length face. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.Statements

/-- Reorder the literal boundary lengths and their zero pattern. -/
def relabelLengthFace {n : ℕ} {Z : Set (Fin n)} (σ : Equiv.Perm (Fin n)) :
    LengthFace n Z ≃ₜ LengthFace n (σ ⁻¹' Z) where
  toFun L := ⟨L.val ∘ σ,fun i => L.property (σ i)⟩
  invFun L := ⟨L.val ∘ σ.symm,fun i => by
    have h := L.property (σ.symm i)
    simpa only [Function.comp_apply,mem_preimage,Equiv.apply_symm_apply] using h⟩
  left_inv L := Subtype.ext (funext fun i => by change L.val (σ (σ.symm i)) = _; rw [σ.apply_symm_apply])
  right_inv L := Subtype.ext (funext fun i => by change L.val (σ.symm (σ i)) = _; rw [σ.symm_apply_apply])
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun L : LengthFace n Z => fun i => L.val (σ i))
    exact continuous_pi (fun i => (continuous_apply (σ i)).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun L : LengthFace n (σ ⁻¹' Z) => fun i => L.val (σ.symm i))
    exact continuous_pi (fun i => (continuous_apply (σ.symm i)).comp continuous_subtype_val)

theorem relabelLengthFace_apply_val {n : ℕ} {Z : Set (Fin n)} (σ : Equiv.Perm (Fin n))
    (L : LengthFace n Z) : (relabelLengthFace σ L).val = L.val ∘ σ := rfl

private theorem relabelLengthFace_symm_apply_val {n : ℕ} {Z : Set (Fin n)} (σ : Equiv.Perm (Fin n))
    (L : LengthFace n (σ ⁻¹' Z)) : ((relabelLengthFace (Z := Z) σ).symm L).val = L.val ∘ σ.symm := rfl

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  {Z Z' : Set (Fin n)} {σ : Equiv.Perm (Fin n)}

private def relabelTotalRepresentative (r : PeripheralRelabelling P σ)
    (U : LengthFace n Z → LengthFace n Z') (hU : ∀ L, (U L).val = L.val ∘ σ)
    (rho : TotalRepresentation P Z) : TotalRepresentation P Z' := by
  let x : BorderedWP.MarkedRepresentation P rho.val.1.val := ⟨rho.val.2,rho.property⟩
  let y := r.move P rho.val.1.val x
  refine ⟨(U rho.val.1,y.val),?_⟩
  change BorderedWP.MixedAdmissible P (U rho.val.1).val y.val
  rw [hU]
  exact y.property

private theorem continuous_relabelTotalRepresentative (r : PeripheralRelabelling P σ)
    (U : LengthFace n Z → LengthFace n Z') (hU : ∀ L, (U L).val = L.val ∘ σ)
    (hCont : Continuous U) : Continuous (relabelTotalRepresentative P r U hU) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk (hCont.comp (continuous_fst.comp continuous_subtype_val))
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous (fun rho : TotalRepresentation P Z => rho.val.2.hom (r.deck d))
  have hRaw : Continuous (fun rho : Representation R => fun d : Deck R.val => rho.hom d) :=
    continuous_induced_dom
  exact (continuous_apply (r.deck d)).comp
    (hRaw.comp (continuous_snd.comp continuous_subtype_val))

private theorem relabelTotalRepresentative_conjugate (r : PeripheralRelabelling P σ)
    (U : LengthFace n Z → LengthFace n Z') (hU : ∀ L, (U L).val = L.val ∘ σ)
    {rho tau : TotalRepresentation P Z} (h : TotalConjugate rho tau) :
    TotalConjugate (relabelTotalRepresentative P r U hU rho)
      (relabelTotalRepresentative P r U hU tau) := by
  refine ⟨congrArg U h.1,?_⟩
  obtain ⟨c,hc⟩ := h.2
  exact ⟨c,fun d => hc (r.deck d)⟩

private theorem relabelTotalRepresentative_eq
    {rho tau : TotalRepresentation P Z}
    (hL : rho.val.1 = tau.val.1) (hWord : ∀ d : Deck R.val, rho.val.2.hom d = tau.val.2.hom d) :
    rho = tau := by
  obtain ⟨⟨L,⟨f⟩⟩,hf⟩ := rho
  obtain ⟨⟨M,⟨g⟩⟩,hg⟩ := tau
  apply Subtype.ext
  exact Prod.ext hL (congrArg Representation.mk (MonoidHom.ext hWord))

/-- The actual topological quotients of all marked holonomies over the
corresponding length faces are identified by the same geometric change. -/
def totalMarkedRelabelHomeomorph (r : PeripheralRelabelling P σ) :
    TotalMarkedClass P Z ≃ₜ TotalMarkedClass P (σ ⁻¹' Z) := by
  let U := relabelLengthFace (Z := Z) σ
  let f := relabelTotalRepresentative P r U (relabelLengthFace_apply_val σ)
  let g := relabelTotalRepresentative P (r.symm P) U.symm (relabelLengthFace_symm_apply_val σ)
  have hf (rho tau : TotalRepresentation P Z) (h : TotalConjugate rho tau) : TotalConjugate (f rho) (f tau) :=
    relabelTotalRepresentative_conjugate P r U (relabelLengthFace_apply_val σ) h
  have hg (rho tau : TotalRepresentation P (σ ⁻¹' Z)) (h : TotalConjugate rho tau) :
      TotalConjugate (g rho) (g tau) :=
    relabelTotalRepresentative_conjugate P (r.symm P) U.symm (relabelLengthFace_symm_apply_val σ) h
  refine {
    toFun := Quot.map f hf
    invFun := Quot.map g hg
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := continuous_quot_map hf
      (continuous_relabelTotalRepresentative P r U (relabelLengthFace_apply_val σ) U.continuous)
    continuous_invFun := continuous_quot_map hg
      (continuous_relabelTotalRepresentative P (r.symm P) U.symm
        (relabelLengthFace_symm_apply_val σ) U.symm.continuous) }
  · intro x
    induction x using Quot.ind with
    | _ rho =>
      change Quot.mk _ (g (f rho)) = Quot.mk _ rho
      apply congrArg (Quot.mk _)
      apply relabelTotalRepresentative_eq P (U.symm_apply_apply rho.val.1)
      intro d
      change rho.val.2.hom (r.deck (r.deck.symm d)) = _
      rw [r.deck.apply_symm_apply]
  · intro x
    induction x using Quot.ind with
    | _ rho =>
      change Quot.mk _ (f (g rho)) = Quot.mk _ rho
      apply congrArg (Quot.mk _)
      apply relabelTotalRepresentative_eq P (U.apply_symm_apply rho.val.1)
      intro d
      change rho.val.2.hom (r.deck.symm (r.deck d)) = _
      rw [r.deck.symm_apply_apply]

/-- On every original marked slice the joint transport is the same
literal fixed-length geometric homeomorphism. -/
theorem totalMarkedRelabelHomeomorph_slice (r : PeripheralRelabelling P σ)
    (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val) :
    totalMarkedRelabelHomeomorph P r (markedSlice P L x) =
      markedSlice P (relabelLengthFace σ L) (r.markedHomeomorph P L.val x) := by
  induction x using Quot.ind with
  | _ rho => rfl

/-- Compare any two original joint charts over the same physical
parameters, restoring the original length order in the target. -/
def jointMarkedRelabelCoordinates {g : ℕ} (r : PeripheralRelabelling P σ)
    (C₀ : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (C₁ : TotalMarkedClass P (σ ⁻¹' Z) ≃ᵐ LengthFace n (σ ⁻¹' Z) × PositiveFNDomain g n) :
    (LengthFace n Z × PositiveFNDomain g n) ≃ᵐ (LengthFace n Z × PositiveFNDomain g n) :=
  C₀.symm.trans ((totalMarkedRelabelHomeomorph P r).toMeasurableEquiv.trans
    (C₁.trans ((relabelLengthFace (Z := Z) σ).symm.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _))))

/-- Relative measure preservation in the actual fixed-length charts
lifts to the entire joint chart with any σ-finite length measure. -/
theorem jointMarkedRelabelCoordinates_measurePreserving {g : ℕ} (r : PeripheralRelabelling P σ)
    (C₀ : TotalMarkedClass P Z ≃ᵐ LengthFace n Z × PositiveFNDomain g n)
    (C₁ : TotalMarkedClass P (σ ⁻¹' Z) ≃ᵐ LengthFace n (σ ⁻¹' Z) × PositiveFNDomain g n)
    (B₀ : ∀ L : LengthFace n Z, BorderedWP.MarkedClass P L.val ≃ₜ PositiveFNDomain g n)
    (B₁ : ∀ L : LengthFace n (σ ⁻¹' Z), BorderedWP.MarkedClass P L.val ≃ₜ PositiveFNDomain g n)
    (h₀ : ∀ (L : LengthFace n Z) x, C₀ (markedSlice P L x) = (L,B₀ L x))
    (h₁ : ∀ (L : LengthFace n (σ ⁻¹' Z)) x, C₁ (markedSlice P L x) = (L,B₁ L x))
    (μ : Measure (LengthFace n Z)) [SFinite μ]
    (hMP : ∀ L : LengthFace n Z, MeasurePreserving
      (((B₀ L).symm.trans (r.markedHomeomorph P L.val)).trans (B₁ (relabelLengthFace σ L)))
      (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n)) :
    MeasurePreserving (jointMarkedRelabelCoordinates P r C₀ C₁)
      (μ.prod (positiveCoordinateMeasure g n)) (μ.prod (positiveCoordinateMeasure g n)) := by
  have hCalc (L : LengthFace n Z) (v : PositiveFNDomain g n) :
      jointMarkedRelabelCoordinates P r C₀ C₁ (L,v) =
        (L, B₁ (relabelLengthFace σ L) (r.markedHomeomorph P L.val ((B₀ L).symm v))) := by
    have hInv : C₀.symm (L,v) = markedSlice P L ((B₀ L).symm v) := by
      apply C₀.injective
      rw [C₀.apply_symm_apply,h₀,(B₀ L).apply_symm_apply]
    change let q := C₁ (totalMarkedRelabelHomeomorph P r (C₀.symm (L,v)))
      ((relabelLengthFace (Z := Z) σ).symm q.1,q.2) = _
    rw [hInv,totalMarkedRelabelHomeomorph_slice,h₁]
    change ((relabelLengthFace (Z := Z) σ).symm (relabelLengthFace σ L),_) = _
    rw [(relabelLengthFace (Z := Z) σ).symm_apply_apply]
  let : SigmaFinite (positiveCoordinateMeasure g n) :=
    SigmaFinite.of_map _ continuous_subtype_val.measurable.aemeasurable (by
      rw [positiveCoordinateMeasure_map]
      infer_instance)
  apply chamber_coordinate_measurePreserving_over_lengths μ _ _ _
    (jointMarkedRelabelCoordinates P r C₀ C₁).measurable
  · rintro ⟨L,v⟩
    rw [hCalc]
  · intro L
    have hEq : (fun v : PositiveFNDomain g n => (jointMarkedRelabelCoordinates P r C₀ C₁ (L,v)).2) =
        (((B₀ L).symm.trans (r.markedHomeomorph P L.val)).trans (B₁ (relabelLengthFace σ L))) :=
      funext (fun v => congrArg Prod.snd (hCalc L v))
    rw [hEq]
    exact hMP L

#print axioms relabelLengthFace
#print axioms totalMarkedRelabelHomeomorph
#print axioms totalMarkedRelabelHomeomorph_slice
#print axioms jointMarkedRelabelCoordinates_measurePreserving

end WP.V5.BoundaryRelabelProposal
