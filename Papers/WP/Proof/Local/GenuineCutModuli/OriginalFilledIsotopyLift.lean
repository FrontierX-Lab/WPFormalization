import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFilledQuotientCuspMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalQuotientEquivariantIsotopy
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskRelativeMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm

/-! An isotopy fixing the actual filled cusp centers lifts on the
original complete chamber and retains its exact deck marking. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology.RelativeHomeomorphGerm

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

local notation "π" => OrbitSurface.projection Δ
local notation "A" => AddedCenters Δ

/-- A genuine filled isotopy preserving all of the literal cusp centers
lifts to the original plane and commutes with every old deck element. -/
theorem exists_original_filled_center_isotopy_lift
    (J : MarkedCenterIsotopy (newPoint Δ)) :
    ∃ F : ℍ ≃ₜ ℍ, IsotopicToIdentity F ∧
      (∀ x, oldPoint Δ (π (F x)) = J.motion 1 (oldPoint Δ (π x))) ∧
      ∀ (a : Δ) x, F (a • x) = a • F x := by
  have hKeep (t : I) (x : FilledPoint Δ) : x ∈ Aᶜ ↔ J.motion t x ∈ Aᶜ := by
    constructor
    · rintro hx ⟨c,hc⟩
      apply hx
      exact ⟨c,(J.motion t).injective ((J.fixed_centers t c).trans hc)⟩
    · rintro hx ⟨c,rfl⟩
      exact hx ⟨c,(J.fixed_centers t c).symm⟩
  let p : OrbitSurface Δ ≃ₜ (Aᶜ : Set (FilledPoint Δ)) :=
    (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [addedCenters_eq_compl_old,compl_compl]))
  let E (t : I) := (J.motion t).subtype (hKeep t)
  let K (t : I) := p.trans ((E t).trans p.symm)
  have hK₀ : K 0 = Homeomorph.refl (OrbitSurface Δ) := by
    apply Homeomorph.ext
    intro x
    apply p.injective
    have he : p (K 0 x) = E 0 (p x) := p.apply_symm_apply _
    rw [he]
    apply Subtype.ext
    change J.motion 0 (p x).val = (p x).val
    rw [J.initial]
    rfl
  have hF : Continuous (fun z : I × OrbitSurface Δ => K z.1 z.2) := by
    apply p.symm.continuous.comp
    exact (J.continuous_motion.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (p.continuous.comp continuous_snd)))).subtype_mk _
  have hI : Continuous (fun z : I × OrbitSurface Δ => (K z.1).symm z.2) := by
    apply p.symm.continuous.comp
    exact (J.continuous_inverse.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (p.continuous.comp continuous_snd)))).subtype_mk _
  obtain ⟨F,hF₀,hFc,hFi,hProjection,hDeck⟩ :=
    exists_original_quotient_isotopy_lift_commutes_with_deck Δ K hK₀ hF hI
  refine ⟨F 1,⟨F,hF₀,rfl,hFc,hFi⟩,fun x => ?_,fun a x => hDeck a 1 x⟩
  change (p (π (F 1 x))).val = J.motion 1 (p (π x)).val
  rw [hProjection 1 x]
  exact congrArg Subtype.val (p.apply_symm_apply _)

/-- Pre- and post-correcting by these actual relative isotopies keeps
the given original based automorphism without any inner ambiguity. -/
theorem exists_corrected_original_marking_lift
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (M : MulAut Δ)
    (hDeck : ∀ (a : Δ) z, F (a • z) = M a • F z)
    (H : FilledPoint Δ ≃ₜ FilledPoint Δ)
    (hH : ∀ x, oldPoint Δ (π (F x)) = H (oldPoint Δ (π x)))
    (L K : MarkedCenterIsotopy (newPoint Δ)) :
    ∃ G : ℍ ≃ₜ ℍ,
      IsotopicToIdentity G ∧ (∀ (a : Δ) x, G (a • x) = M a • G x) ∧
      ∀ x, oldPoint Δ (π (G x)) =
        ((L.motion 1).trans ((H.trans (K.motion 1)).trans (L.motion 1).symm)) (oldPoint Δ (π x)) := by
  obtain ⟨L₀,hL₀,hL,hLD⟩ := exists_original_filled_center_isotopy_lift Δ L
  obtain ⟨K₀,hK₀,hK,hKD⟩ := exists_original_filled_center_isotopy_lift Δ K
  let G := L₀.trans ((F.trans K₀).trans L₀.symm)
  refine ⟨G,plane_isotopicToIdentity_composition hL₀
    (plane_isotopicToIdentity_composition (plane_isotopicToIdentity_composition hF hK₀)
      (plane_isotopicToIdentity_symm hL₀)),?_,?_⟩
  · intro a x
    have hInv (b : Δ) (y : ℍ) : L₀.symm (b • y) = b • L₀.symm y := by
      apply L₀.injective
      rw [L₀.apply_symm_apply,hLD,L₀.apply_symm_apply]
    change L₀.symm (K₀ (F (L₀ (a • x)))) = _
    rw [hLD,hDeck,hKD,hInv]
    rfl
  · intro x
    have hBack (y : ℍ) : oldPoint Δ (π (L₀.symm y)) =
        (L.motion 1).symm (oldPoint Δ (π y)) := by
      apply (L.motion 1).injective
      rw [(L.motion 1).apply_symm_apply,← hL,L₀.apply_symm_apply]
    change oldPoint Δ (π (L₀.symm (K₀ (F (L₀ x))))) = _
    rw [hBack,hK,hH,hL]
    rfl

end WP.V5.Local.MarkedReference
