import Papers.WP.Proof.Local.TightShortGeodesic
import Papers.WP.Proof.Tight.JointTightExtension

/-! Both portions of a self-intersecting strict minimum survive capping.
Their total physical translation length is bounded by the original length. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightFactors
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

open TightWords CuspShore PrunedWeights CuspAxisTest

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments TightGeometry
open TightMinimum

def Split (q : MarkedClass P L) (w : ReferenceUnorientedWord R) : Prop :=
  ∃ b d : Deck R.val, referenceUnorientedWord (b * d) = w ∧
    Survives P (referenceUnorientedWord b) ∧ Survives P (referenceUnorientedWord d) ∧
    TightWords.length q (referenceUnorientedWord b) +
      TightWords.length q (referenceUnorientedWord d) ≤ TightWords.length q w

lemma survive (q : MarkedClass P L) (b d : Deck R.val)
    (ht : TightPointLaw.Minimum q (referenceUnorientedWord (b * d)))
    (hb : TightWords.length q (referenceUnorientedWord b) <
      TightWords.length q (referenceUnorientedWord (b * d)))
    (hd : TightWords.length q (referenceUnorientedWord d) <
      TightWords.length q (referenceUnorientedWord (b * d))) :
    Survives P (referenceUnorientedWord b) ∧ Survives P (referenceUnorientedWord d) := by
  rw [survives_deck, survives_deck]
  constructor
  · intro h
    have he : word P 0 (b * d) = word P 0 d :=
      Quot.sound (Or.inr (by rw [mul_inv_cancel_right]; exact h))
    exact hd.ne (congrArg (TightWords.length q)
      (ht.2 (referenceUnorientedWord d) he.symm hd.le))
  intro h
  have he : word P 0 (b * d) = word P 0 b :=
    Quot.sound (Or.inr (Subgroup.Normal.conj_mem inferInstance d h b))
  exact hb.ne (congrArg (TightWords.length q)
    (ht.2 (referenceUnorientedWord b) he.symm hb.le))

section Marked
variable (q : MarkedClass P (fun _ => 0)) (Λ : SurfaceGroup)
  (l : SL2Lift (Deck Λ)) [IsCancelSMul l.group ℍ]
  (f : Deck R.val ≃* Deck Λ)
  (hp : ∀ b : Deck R.val,
    TightWords.length q (referenceUnorientedWord b) = physicalLength (f b : PSL2))

include hp in
theorem at_return (a : PSLAxis Λ)
    (ha : TightPointLaw.Minimum q (referenceUnorientedWord (f.symm a.deck)))
    {s t : ℝ} (hs : s ∈ Ico 0 a.period) (ht : t ∈ Ico 0 a.period) (hst : s < t)
    (d : Deck Λ) (hd : (d : PSL2) • a.axis s = a.axis t) :
    Split q (referenceUnorientedWord (f.symm a.deck)) := by
  let b := a.deck * d⁻¹
  have hb : (b : PSL2) • a.axis t = a.axis (s + a.period) := by
    rw [← hd]
    change ((a.deck : PSL2) * (d : PSL2)⁻¹) • _ = _
    rw [mul_smul, inv_smul_smul, a.translates]
  have hl (c : Deck Λ) {u v : ℝ} (h : (c : PSL2) • a.axis u = a.axis v) :
      TightWords.length q (referenceUnorientedWord (f.symm c)) ≤ |u - v| := by
    rw [hp, f.apply_symm_apply]
    exact (physical_lower _ (a.axis u)).trans_eq (by rw [h, a.isometry.dist_eq, Real.dist_eq])
  have he : TightWords.length q (referenceUnorientedWord (f.symm a.deck)) = a.period := by
    rw [hp, f.apply_symm_apply]
    exact pslWaistLength_eq_period _ a.axis a.isometry _ a.period_pos a.translates
  have hprod : f.symm b * f.symm d = f.symm a.deck := by
    rw [← map_mul, show b * d = a.deck by exact inv_mul_cancel_right _ _]
  have h₁ := hl _ hb
  have h₂ := hl _ hd
  rw [abs_of_nonpos (by linarith [hs.1, ht.2] : t - (s + a.period) ≤ 0)] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr hst.le)] at h₂
  have h := survive q (f.symm b) (f.symm d) (by rwa [hprod]) (by rw [hprod]; linarith)
    (by rw [hprod]; linarith [hs.1, ht.2])
  exact ⟨_, _, congrArg referenceUnorientedWord hprod, h.1, h.2, by linarith⟩

include hp in
theorem native (c : Classes.Primitive l.group)
    (ha : TightPointLaw.Minimum q (TightClasses.label Λ l f c))
    (hn : ¬TightClasses.NativeSimple Λ l c) : Split q (TightClasses.label Λ l f c) := by
  let a := nativeReferencePSLAxis Λ l c
  by_contra h
  apply hn
  have hu {s t : ℝ} (hs : s ∈ Ico 0 a.period) (ht : t ∈ Ico 0 a.period) (hst : s < t)
      (he : OrbitSurface.projection l.group (a.axis s) =
        OrbitSurface.projection l.group (a.axis t)) : False := by
    obtain ⟨d, hd⟩ := (OrbitSurface.projection_eq_iff l.group _ _).mp he
    apply h
    apply at_return q Λ f hp a ha hs ht hst (l.equivalence d)
    rw [CoherentLift.lift_action]
    exact hd
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun e => hu ht hs e he.symm)
    (le_of_not_gt fun e => hu hs ht e he)

variable [DiscreteTopology l.group] (F : ℍ ≃ₜ ℍ)
  (hF : ∀ (d : Deck R.val) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
  (hAx : ∀ d : Deck R.val, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2))

include l hp hF hAx in
theorem nonsimple {w : ReferenceUnorientedWord R} (hw : Primitive w)
    (ht : TightPointLaw.Minimum q w) (hn : ¬Simple P w) : Split q w := by
  obtain ⟨e, he⟩ := TightClasses.enumerate q Λ l f hp
  let a : TightClasses.Catalogue q := ⟨⟨w, TightPointLaw.positive q rfl _ ht.1⟩, hw⟩
  have e' : w = TightClasses.label Λ l f (e.symm a) := by
    simpa only [e.apply_symm_apply] using he (e.symm a)
  rw [e'] at ht hn ⊢
  exact native q Λ l f hp _ ht (mt (TightClasses.simple_iff q Λ l f hp F hF hAx _).mp hn)

end Marked

theorem factors (q : MarkedClass P L) (hL : L = fun _ => 0)
    {w : ReferenceUnorientedWord R} (hw : Primitive w)
    (ht : TightPointLaw.Minimum q w) (hn : ¬Simple P w) : Split q w := by
  subst L
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have he : toMarkedClass ρ = q := hρ
  rw [← he] at ht ⊢
  let τ : FN.MarkedRepresentation P :=
    ⟨ρ.val, ((actualZeroSliceIdentification P).admissible_iff ρ.val).mp ρ.property⟩
  let Λ := FN.markedImage τ
  let l := surfaceLift Λ
  let _ : IsCancelSMul (Deck Λ) ℍ := native_free_of_torsionFree (Deck Λ) Λ.property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Λ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Λ) l
  obtain ⟨F, _, hAct⟩ := τ.property.marking
  exact nonsimple (toMarkedClass ρ) Λ l (markedImageDeckEquiv τ) (TightWords.physical ρ)
    F hAct (actual_marked_image_axial_iff τ) hw ht hn

variable {g : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))

local notation "Z₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
set_option quotPrecheck false
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X

theorem longer (δ : ℝ) (ht : geodesics.NoSimpleLengthTies (X := X))
    (hmin : ∀ γ : Z₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      δ < geodesics.length γ)
    (γ : Z₀) (hp : geodesics.primitive γ) (hu : geodesics.IsTight γ)
    (hn : ¬geodesics.simple γ) : 2 * δ < geodesics.length γ := by
  have hpos := TightPointLaw.positive (q₀) (append_zero_lengths 0 n)
  obtain ⟨b, d, hw, hb, hd, hl⟩ :=
    factors (q₀) (append_zero_lengths 0 n) hp ((TightPointLaw.tight_iff X γ).mp hu) hn
  have hlow (w) (he : Survives (P₀) w) : δ < TightWords.length (q₀) w := by
    obtain ⟨v, hv, h⟩ := exists_least (q₀) hpos he
    let c : Z₀ := ⟨v, hpos v h.1⟩
    exact (hmin c hv ((TightPointLaw.tight_iff X c).mpr (minimal_tight X ht h))
      (marked_simple _ (append_zero_lengths 0 n) h)).trans_le (h.2 w he)
  change 2 * δ < TightWords.length (q₀) γ.val
  linarith [hlow _ hb, hlow _ hd]

end WP.V5.GenuineChildCut.TightFactors
end
