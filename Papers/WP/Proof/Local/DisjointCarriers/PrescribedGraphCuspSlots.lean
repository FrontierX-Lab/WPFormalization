import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphFrames
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicGeneration

/-! The prescribed zero slots carry the original inherited cusp labels
and their literal marked PSL generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_conjugate_iff)
open GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} (D : MulticurveCutData n r) {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  (x : PositiveLengths r)
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

def prescribedCuspSlot (j : Fin n) : Fin (D.boundaryCount (D.cuspVertex j)) :=
  Fintype.equivFin (D.Boundary (D.cuspVertex j)) (Sum.inl ⟨j,rfl⟩)

@[simp] theorem prescribedCuspSlot_length (j : Fin n) :
    D.boundaryLengths x.val (D.cuspVertex j) (prescribedCuspSlot D j) = 0 := by
  simp only [MulticurveCutData.boundaryLengths,prescribedCuspSlot,Equiv.symm_apply_apply]

theorem exists_prescribedCuspSlot_of_zero {c : Fin D.components}
    {i : Fin (D.boundaryCount c)} (hi : D.boundaryLengths x.val c i = 0) :
    ∃ j : Fin n, ∃ h : D.cuspVertex j = c,
      Fin.cast (congrArg D.boundaryCount h) (prescribedCuspSlot D j) = i := by
  let E := Fintype.equivFin (D.Boundary c)
  change (match E.symm i with | Sum.inl _ => 0 | Sum.inr e => x.val e.val.1) = 0 at hi
  rcases h : E.symm i with ⟨j,hj⟩ | ⟨e,he⟩
  · subst c
    exact ⟨j,rfl,by
      change E (Sum.inl ⟨j,rfl⟩) = i
      rw [← h,E.apply_symm_apply]⟩
  · rw [h] at hi
    exact (x.property e.1).ne' hi |>.elim

theorem prescribedCuspSlot_injective_at_vertex {j k : Fin n}
    (h : D.cuspVertex j = D.cuspVertex k)
    (he : Fin.cast (congrArg D.boundaryCount h) (prescribedCuspSlot D j) =
      prescribedCuspSlot D k) : j = k := by
  let label (c : Fin D.components) (s : Fin (D.boundaryCount c)) : Option (Fin n) :=
    match (Fintype.equivFin (D.Boundary c)).symm s with
    | Sum.inl j => some j.val
    | Sum.inr _ => none
  have hLabel (i : Fin n) : label (D.cuspVertex i) (prescribedCuspSlot D i) = some i := by
    unfold label prescribedCuspSlot
    rw [Equiv.symm_apply_apply]
  have hTransport {c e : Fin D.components} (hc : c = e) (s : Fin (D.boundaryCount c)) :
      label e (Fin.cast (congrArg D.boundaryCount hc) s) = label c s := by subst e; rfl
  exact Option.some.inj ((hLabel j).symm.trans
    ((hTransport h (prescribedCuspSlot D j)).symm.trans
      ((congrArg (label (D.cuspVertex k)) he).trans (hLabel k))))

variable {D x}

def prescribedCuspDeck (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (j : Fin n) : PSL2 :=
  (ρ (D.cuspVertex j)).val.hom
    ((pieceReference W₀ D st (D.cuspVertex j)).generator (prescribedCuspSlot D j))

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

def placedCuspDeck (q : Fin D.components → PSL2) (j : Fin n) : PSL2 :=
  q (D.cuspVertex j) * prescribedCuspDeck ρ j * (q (D.cuspVertex j))⁻¹

theorem placedCuspDeck_mem (j : Fin n) :
    placedCuspDeck (ρ := ρ) q j ∈ (F.nativeAlgebra q).group (D.cuspVertex j) :=
  ⟨_,⟨_,rfl⟩,rfl⟩

theorem placedCuspDeck_isParabolic (q : Fin D.components → PSL2) (j : Fin n) :
    IsParabolicPSL (placedCuspDeck (ρ := ρ) q j) := by
  let c := D.cuspVertex j
  let i := prescribedCuspSlot D j
  let g := (pieceReference W₀ D st c).generator i
  apply (isParabolicPSL_conjugate_iff (q c) _).mpr
  exact ((ρ c).property.cusps g).mpr
    ⟨i,1,1,prescribedCuspSlot_length D x j,one_ne_zero,by simp [g]⟩

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
