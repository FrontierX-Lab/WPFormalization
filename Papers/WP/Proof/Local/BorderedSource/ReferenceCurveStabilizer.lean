import Papers.WP.Proof.Local.BorderedSource.ReferenceCutCoverBorel
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup
import Mathlib.Tactic.Group

/-! The actual fixed-curve cover is the quotient of the original marked
representation space by its genuine reference-word stabilizer. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource (GeometricMarkingGroup actualGeometricMarkingGroup mappingClassOf)

private theorem pslConj_refl {Γ : SurfaceGroup} (a : Deck Γ) : pslConjugateOrInverse a a :=
  ⟨1,Or.inl (by simp)⟩

private theorem pslConj_symm {Γ : SurfaceGroup} {a b : Deck Γ}
    (h : pslConjugateOrInverse a b) : pslConjugateOrInverse b a := by
  obtain ⟨c,h | h⟩ := h
  · exact ⟨c⁻¹,Or.inl (by rw [h]; group)⟩
  · exact ⟨c⁻¹,Or.inr (by rw [h]; group)⟩

private theorem pslConj_trans {Γ : SurfaceGroup} {a b c : Deck Γ}
    (hab : pslConjugateOrInverse a b) (hbc : pslConjugateOrInverse b c) :
    pslConjugateOrInverse a c := by
  obtain ⟨u,hu | hu⟩ := hab <;> obtain ⟨v,hv | hv⟩ := hbc
  · exact ⟨v*u,Or.inl (by rw [hv,hu]; group)⟩
  · exact ⟨v*u,Or.inr (by rw [hv,hu]; group)⟩
  · exact ⟨v*u,Or.inr (by rw [hv,hu]; group)⟩
  · exact ⟨v*u,Or.inl (by rw [hv,hu]; group)⟩

theorem pslConjugateOrInverse_map {Γ Δ : SurfaceGroup} (f : Deck Γ ≃* Deck Δ) {a b : Deck Γ}
    (h : pslConjugateOrInverse a b) : pslConjugateOrInverse (f a) (f b) := by
  obtain ⟨c,h | h⟩ := h
  · exact ⟨f c,Or.inl (by rw [h,map_mul,map_mul,map_inv])⟩
  · exact ⟨f c,Or.inr (by rw [h,map_mul,map_mul,map_inv,map_inv])⟩

theorem pslConjugateOrInverse_equivalence {Γ : SurfaceGroup} :
    Equivalence (pslConjugateOrInverse (Γ:=Γ)) :=
  ⟨pslConj_refl,fun h => pslConj_symm h,fun h k => pslConj_trans h k⟩

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (M : GeometricMarkingGroup P) (b : Deck R.val)

/-- The original stabilizer before passing to the outer mapping class group.
It consists exactly of the allowable geometric changes fixing the given
unoriented primitive word. -/
def referenceCurveStabilizerAut : Subgroup M.geometricAut where
  carrier := {a | pslConjugateOrInverse b (a.val b)}
  one_mem' := pslConj_refl _
  mul_mem' := fun {a c} ha hc => pslConj_trans ha (pslConjugateOrInverse_map a.val hc)
  inv_mem' := fun {a} ha => by
    change pslConjugateOrInverse b (a.val.symm b)
    apply pslConj_symm
    simpa only [MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map a.val.symm ha

include M in
theorem referenceCutRelation_equivalence :
    Equivalence (referenceCutRelation (P:=P) (L:=L) b) := by
  constructor
  · intro ρ
    exact ⟨1,WPSource.geometricMarkingChange_one P,pslConj_refl b,1,fun x => by simp⟩
  · intro ρ σ h
    obtain ⟨a,ha,hb,u,hu⟩ := h
    let A : M.geometricAut := ⟨a,(M.geometric_mem a).mpr ha⟩
    let a₀ : referenceCurveStabilizerAut M b := ⟨A,hb⟩
    have hOld : pslConjugateOrInverse b (a⁻¹ b) := (a₀⁻¹).property
    refine ⟨a⁻¹,(M.geometric_mem _).mp (A⁻¹).property,hOld,u⁻¹,fun d => ?_⟩
    have hv : σ.val.hom (a⁻¹ d) = u⁻¹ * ρ.val.hom d * u := by
      simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using hu (a⁻¹ d)
    rw [hv]
    group
  · intro ρ σ τ h h'
    obtain ⟨a,ha,hb,u,hu⟩ := h
    obtain ⟨c,hc,hd,v,hv⟩ := h'
    let A : M.geometricAut := ⟨a,(M.geometric_mem a).mpr ha⟩
    let C : M.geometricAut := ⟨c,(M.geometric_mem c).mpr hc⟩
    let a₀ : referenceCurveStabilizerAut M b := ⟨A,hb⟩
    let c₀ : referenceCurveStabilizerAut M b := ⟨C,hd⟩
    have hFix : pslConjugateOrInverse b ((a*c) b) := (a₀*c₀).property
    refine ⟨a*c,(M.geometric_mem _).mp (A*C).property,hFix,u*v,fun d => ?_⟩
    rw [hv,hu]
    change v⁻¹ * (u⁻¹ * ρ.val.hom (a (c d)) * u) * v =
      (u*v)⁻¹ * ρ.val.hom (a (c d)) * (u*v)
    group

include M in
theorem referenceCutPoint_eq_iff (ρ σ : BorderedWP.MarkedRepresentation P L) :
    referenceCutPoint b ρ = referenceCutPoint b σ ↔ referenceCutRelation b ρ σ :=
  ⟨fun h => (referenceCutRelation_equivalence (L:=L) M b).eqvGen_iff.mp (Quot.eqvGen_exact h),
    Quot.sound⟩

/-- Forget absolute position while keeping the physical reference curve. -/
def markedToReferenceCutCover : BorderedWP.MarkedClass P L → ReferenceCutCover P L b :=
  Quot.lift (referenceCutPoint b) (by
    rintro ρ σ ⟨u,hu⟩
    exact Quot.sound ⟨1,WPSource.geometricMarkingChange_one P,pslConj_refl b,u,
      fun d => by simpa using hu d⟩)

@[simp] theorem markedToReferenceCutCover_toMarkedClass (ρ : BorderedWP.MarkedRepresentation P L) :
    markedToReferenceCutCover b (BorderedWP.toMarkedClass ρ) = referenceCutPoint b ρ := rfl

theorem isQuotientMap_markedToReferenceCutCover :
    IsQuotientMap (markedToReferenceCutCover (P:=P) (L:=L) b) := by
  have hMark : IsQuotientMap (BorderedWP.toMarkedClass (P:=P) (L:=L)) := isQuotientMap_quot_mk
  have hCut : IsQuotientMap (referenceCutPoint (P:=P) (L:=L) b) := isQuotientMap_quot_mk
  exact hMark.of_comp_isQuotientMap hCut

theorem referenceCutForget_markedToReferenceCutCover (x : BorderedWP.MarkedClass P L) :
    referenceCutForget b (markedToReferenceCutCover b x) = BorderedWP.forgetMarking P L x := by
  induction x using Quot.ind with
  | _ ρ => rfl

/-- The quotient uses precisely the actual stabilizer action in the original
fixed-boundary Fenchel–Nielsen source. -/
theorem markedToReferenceCutCover_fibres
    (C : BorderedWP.InversePrecompositionAction P L M)
    (x y : BorderedWP.MarkedClass P L) :
    markedToReferenceCutCover b x = markedToReferenceCutCover b y ↔
      ∃ a : referenceCurveStabilizerAut M b,
        BorderedWP.move P L C (mappingClassOf P M a.val) x = y := by
  induction x using Quot.ind with
  | _ ρ =>
    induction y using Quot.ind with
    | _ σ =>
      change referenceCutPoint b ρ = referenceCutPoint b σ ↔
        ∃ a : referenceCurveStabilizerAut M b,
          BorderedWP.move P L C (mappingClassOf P M a.val) (BorderedWP.toMarkedClass ρ) =
            BorderedWP.toMarkedClass σ
      constructor
      · intro h
        obtain ⟨a,ha,hFix,u,hu⟩ :=
          (referenceCutPoint_eq_iff (actualGeometricMarkingGroup P) b ρ σ).mp h
        let A : M.geometricAut := ⟨a,(M.geometric_mem a).mpr ha⟩
        let a₀ : referenceCurveStabilizerAut M b := ⟨A,hFix⟩
        refine ⟨a₀⁻¹,?_⟩
        change C.action.smul (mappingClassOf P M (a₀⁻¹).val) (BorderedWP.toMarkedClass ρ) = _
        rw [C.on_representatives]
        exact Quot.sound ⟨u,hu⟩
      · rintro ⟨a,ha⟩
        change C.action.smul (mappingClassOf P M a.val) (BorderedWP.toMarkedClass ρ) = _ at ha
        rw [C.on_representatives] at ha
        have ha₁ : referenceCutRelation b ρ
            ⟨BorderedWP.precompose P L a.val ρ,C.admissible a.val ρ⟩ :=
          ⟨(a⁻¹).val.val,(M.geometric_mem _).mp (a⁻¹).val.property,(a⁻¹).property,1,
            fun d => by simp [BorderedWP.precompose]⟩
        exact (Quot.sound ha₁).trans (congrArg (markedToReferenceCutCover b) ha)

end WP.V5.Local.BorderedSource
