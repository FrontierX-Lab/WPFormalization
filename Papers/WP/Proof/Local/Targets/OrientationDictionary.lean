import Papers.WP.Proof.Local.Targets.NativePointedQuotientLifting
import Papers.WP.Proof.Local.Targets.MeasuredQuotients

/-! Minimal deterministic orientation dictionary. The Brownian measured class
forgets orientation, so rotations alone do not describe all of its fibers.
No bijection between unframed laws and PSL invariant subgroup laws is claimed. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

/-- The actual K=PSO(2) stabilizer action on framed PSL subgroup states. -/
def RotationallyConjugate (Γ Δ : SurfaceGroup) : Prop :=
  ∃ k : PSL2, k • UpperHalfPlane.I = UpperHalfPlane.I ∧ frameConjugate k Γ.val = Δ.val

/-- Actual full hyperbolic-isometry stabilizer conjugacy, allowing reflection.
Deck subgroups are compared inside the same actual isometry group of ℍ. -/
def FullyPointedlyConjugate (Γ Δ : SurfaceGroup) : Prop :=
  ∃ e : DeckIsometry, e UpperHalfPlane.I = UpperHalfPlane.I ∧
    ((Deck Γ).map pslToIsometryHom).comap (MulAut.conj e).toMonoidHom =
      (Deck Δ).map pslToIsometryHom

/-- Ordinary quotient-covering theorem. K-related framed states become the
same unframed pointed measured surface, but the reverse is not asserted. -/
theorem rotationallyConjugate_forget (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) (h : RotationallyConjugate Γ Δ) :
    quotientClass C Γ = quotientClass C Δ := by
  obtain ⟨k,hI,hk⟩ := h
  have hSub : Deck Δ = (Deck Γ).map (MulAut.conj k⁻¹).toMonoidHom := by
    change (Δ : SubgroupState).group = _
    rw [← congrArg SubgroupState.group hk]
    change (Deck Γ).comap (MulAut.conj k).toMonoidHom = _
    have hEq : (MulAut.conj k).symm = MulAut.conj k⁻¹ := by
      ext a
      simp
    rw [Subgroup.comap_equiv_eq_map_symm', hEq]
  have hConj : IsometricDeckConjugacy Γ Δ (pslToIsometryHom k⁻¹) := by
    change ((Deck Γ).map pslToIsometryHom).map _ = (Deck Δ).map _
    rw [hSub, Subgroup.map_map, Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro a
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_inv, MulAut.conj_inv_apply, map_mul]
  exact native_quotientClass_eq_of_deck_conjugacy C Γ Δ _ hConj (by
    change k⁻¹ • UpperHalfPlane.I = UpperHalfPlane.I
    conv_lhs => rw [← hI]
    rw [inv_smul_smul])

/-- Full-isometry deterministic dictionary, separately from any theorem on
invariant random subgroups. The stabilizer includes orientation reversal. -/
theorem quotientClass_eq_iff_full_conjugacy (C : QuotientClassicalGeometry)
    (Γ Δ : SurfaceGroup) :
    quotientClass C Γ = quotientClass C Δ ↔ FullyPointedlyConjugate Γ Δ := by
  constructor
  · intro h
    let R (X Y : ProperPointedMeasured) :=
      RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured
    have hEquiv : Equivalence R :=
      ⟨fun X => ProperZero.measured_refl X.toPointedMeasured, fun h => ProperZero.measured_symm h,
        fun h k => ProperZero.measured_trans h k⟩
    obtain ⟨F,hF,_⟩ := hEquiv.eqvGen_iff.mp (Quot.eqvGen_exact h)
    obtain ⟨E,hI,hConj⟩ := native_pointed_quotient_deck_conjugacy C F hF
    refine ⟨E.symm, E.symm_apply_eq.mpr hI.symm, ?_⟩
    have hEq : (MulAut.conj E).symm = MulAut.conj E.symm := by
      apply MulEquiv.ext
      intro a
      change (MulAut.conj E).symm a = MulAut.conj E⁻¹ a
      rw [MulAut.conj_symm_apply, MulAut.conj_apply, inv_inv]
    rw [← hEq, Subgroup.comap_equiv_eq_map_symm']
    exact hConj
  · rintro ⟨E,hI,hConj⟩
    have hEq : (MulAut.conj E).symm = MulAut.conj E.symm := by
      apply MulEquiv.ext
      intro a
      change (MulAut.conj E).symm a = MulAut.conj E⁻¹ a
      rw [MulAut.conj_symm_apply, MulAut.conj_apply, inv_inv]
    rw [Subgroup.comap_equiv_eq_map_symm', hEq] at hConj
    exact native_quotientClass_eq_of_deck_conjugacy C Γ Δ E.symm hConj
      (E.symm_apply_eq.mpr hI.symm)

/-- An IRS supported on actual discrete torsion-free PSL subgroups. This is
a property to prove for a law, rather than a field of a local-limit object. -/
def IsSurfaceIRS (mu : Measure SurfaceGroup) : Prop :=
  IsProbabilityMeasure mu ∧
    IsConjugationInvariant (mu.map (fun Γ : SurfaceGroup => Γ.val))

/-- The actual forward forgetful pushforward. It is not asserted invertible.
Mass transport additionally needs the missing doubly pointed Borel dictionary. -/
def unframedQuotientLaw (C : QuotientClassicalGeometry) (mu : Measure SurfaceGroup) :
    Measure (HyperbolicClass C) := mu.map (hyperbolicQuotientClass C)

theorem unframedQuotientLaw_isProbability (C : QuotientClassicalGeometry)
    (mu : Measure SurfaceGroup) [IsProbabilityMeasure mu] :
    IsProbabilityMeasure (unframedQuotientLaw C mu) := by
  constructor
  rw [unframedQuotientLaw, Measure.map_apply (measurable_hyperbolicQuotientClass C)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

end WP.V5.Local.Statements
