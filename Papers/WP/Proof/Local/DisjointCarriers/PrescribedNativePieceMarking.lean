import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspSlots
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChamberMarkingAction
import Papers.WP.Proof.Local.NativeCoreCoordinates.FiniteCut

/-! The actual matrix group of a placed native chamber has the exact
original reference-deck marking of the prescribed mixed piece. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.ActualCutFibre WP.V5.Local.NativeCoreDeck
open WP.V5.Stage1.CoherentLift WP.V5.NativeCoordinates
open WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (cut : Fin r → PSLAxis Γ)
  (c : Fin D.components) (z : ℍ)

local notation "K" => orderedCut l.group (prescribedNativeTuple Γ l cut)
local notation "Γ'" => cutSurface Γ l K z
local notation "C" => pieceGroup l.group K z
local notation "R" => (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference

/-- Identify the given original developed vertex words with the literal
matrix deck subgroup, using the given placement and no re-marking. -/
theorem exists_prescribed_native_piece_marking
    (hGroup : Deck Γ' = (F.nativeAlgebra q).group c) :
    ∃ (e : Deck (R).val ≃* C) (H : ℍ ≃ₜ ℍ),
      IsotopicToIdentity H ∧
      (∀ (a : Deck (R).val) (p : ℍ), H ((a : PSL2) • p) = e a • H p) ∧
      ∀ a : Deck (R).val, (QuotientGroup.mk (e a : SL(2, ℝ)) : PSL2) =
        q c * (ρ c).val.hom a * (q c)⁻¹ := by
  let f := (MulAut.conj (q c)).toMonoidHom.comp (ρ c).val.hom
  have hRange : f.range = Deck Γ' := by
    rw [MonoidHom.range_comp,hGroup]
    rfl
  let g : Deck (R).val →* Deck Γ' := f.codRestrict (Deck Γ') fun a =>
    hRange ▸ (show f a ∈ f.range from ⟨a,rfl⟩)
  have hInj : Function.Injective g := by
    intro a b hab
    apply (ρ c).property.faithful
    exact (MulAut.conj (q c)).injective (congrArg Subtype.val hab)
  have hSurj : Function.Surjective g := by
    intro b
    obtain ⟨a,ha⟩ := (hRange.symm ▸ b.property : b.val ∈ f.range)
    exact ⟨a,Subtype.ext ha⟩
  let E := MulEquiv.ofBijective g ⟨hInj,hSurj⟩
  let m := withNativeGroup (Deck Γ') (cutLift Γ l K z) C (cutLift_group Γ l K z).symm
  let e := E.trans m.equivalence.symm
  obtain ⟨L,hL,hMark⟩ := (ρ c).property.marking
  have hAct (a : Deck (R).val) (p : ℍ) :
      (e a : SL(2, ℝ)) • p = (q c * (ρ c).val.hom a * (q c)⁻¹) • p := by
    have h := lift_action (Deck Γ') m (e a) p
    change (m.equivalence (m.equivalence.symm (E a)) : PSL2) • p = _ at h
    rw [m.equivalence.apply_symm_apply] at h
    exact h.symm
  let H := L.trans (Homeomorph.smul (q c))
  refine ⟨e,H,plane_isotopicToIdentity_composition hL (psl_smul_isotopicToIdentity _),?_,?_⟩
  · intro a p
    change q c • L ((a : PSL2) • p) = (e a : SL(2, ℝ)) • (q c • L p)
    rw [hMark,hAct,mul_smul,mul_smul,inv_smul_smul]
  · intro a
    rw [m.projects]
    change (m.equivalence (m.equivalence.symm (E a)) : PSL2) = _
    rw [m.equivalence.apply_symm_apply]
    rfl

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
