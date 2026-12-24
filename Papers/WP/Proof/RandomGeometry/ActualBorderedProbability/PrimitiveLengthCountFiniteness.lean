import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthCount
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.GeodesicBoundary
import Papers.WP.Proof.Geometry.ActualCorePrimitiveGeometry.Spectrum
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteCutPantsModel.LiftedCoreArea
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! Bounded length windows have finite primitive counts on every original
marked surface. The same geometric axis and period enter the finite-core
catalogue, including original geodesic boundary components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENat UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge

private theorem actual_native_axis_class_injective_on_signed_classes
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
    (a b : PSLAxis Γ)
    (h : Classes.classOf l.group (axisToNative Γ l a) =
      Classes.classOf l.group (axisToNative Γ l b)) :
    PrimitiveLengthConjugateOrInverse a.deck b.deck := by
  let e := axisDeckEquiv Γ l
  rcases (Classes.class_eq_iff l.group _ _).mp h with ⟨d, h | h⟩
  · refine ⟨e d, Or.inl ?_⟩
    simpa only [axisToNative, e, map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e h
  · refine ⟨e d, Or.inr ?_⟩
    simpa only [axisToNative, e, map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg e h

/-- A bounded window has finite count on the genuine bordered quotient.
Every tuple injects into the short primitive catalogue of the same finite core. -/
theorem actualPrimitiveLengthCount_ne_top_of_bddAbove
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)
    (I : Set ℝ) (hI : BddAbove I) (x : Moduli P L) :
    actualPrimitiveLengthCount P L I x ≠ ⊤ := by
  classical
  obtain ⟨A, hA⟩ := hI
  induction x using Quot.ind with
  | _ ρ =>
    let Γ := markedImage ρ
    let l := surfaceLift Γ
    let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
    let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
    let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
    let C := CoreCover.coreDomain (Deck Γ)
    have hInterior : (interior C).Nonempty := ρ.property.core_interior_nonempty
    have hGeo := CoreCover.coreDomain_locallyGeodesicBoundary_of_nonempty_interior
      (Deck Γ) hInterior
    have hArea : OrbitSurface.area l.group (imageDomain l.group C) ≠ ⊤ :=
      (FiniteCutPantsModel.lifted_core_area_eq Γ l).symm.trans_ne ρ.property.core_finite
    obtain ⟨o, ho⟩ := hInterior
    let short := CoreCatalogue.shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
      (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
      hGeo o ho hArea A
    have hShort (q : Classes.Primitive l.group) : q ∈ short ↔ Classes.length l.group q ≤ A :=
      CoreCatalogue.mem_shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
        (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
        hGeo o ho hArea A q
    have hSize (k : ℕ) (hk : MarkedPrimitiveLengthTuple ρ (fun _ : Fin k => I)) :
        k ≤ short.card := by
      obtain ⟨a, hp, hDistinct, hWindow⟩ := (markedPrimitiveLengthTuple_actual_deck_iff ρ _).mp hk
      have hAx (i : Fin k) := (hWindow i).1
      choose f hf p hPos hMove using hAx
      let axis (i : Fin k) : PSLAxis Γ :=
        ⟨a i, f i, hf i, p i, hPos i, hMove i, (hp i).2⟩
      let c (i : Fin k) := Classes.classOf l.group (axisToNative Γ l (axis i))
      have hLen (i : Fin k) : Classes.length l.group (c i) = pslWaistLength (a i : PSL2) :=
        (Classes.period_class l.group (axisToNative Γ l (axis i))).trans
          (pslWaistLength_eq_period _ _ (hf i) _ (hPos i) (hMove i)).symm
      let u (i : Fin k) : {q // q ∈ short} :=
        ⟨c i, (hShort (c i)).mpr ((hLen i).trans_le (hA (hWindow i).2))⟩
      have hInj : Function.Injective u := by
        intro i j hij
        by_contra hne
        exact hDistinct i j hne (actual_native_axis_class_injective_on_signed_classes Γ l
          (axis i) (axis j) (congrArg Subtype.val hij))
      simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective u hInj
    intro hTop
    have hThreshold : ((short.card + 1 : ℕ) : ℕ∞) ≤
        actualPrimitiveLengthCount P L I (toModuli ρ) := by
      rw [show actualPrimitiveLengthCount P L I (toModuli ρ) = ⊤ from hTop]
      exact le_top
    have hTuple : MarkedPrimitiveLengthTuple ρ (fun _ : Fin (short.card + 1) => I) :=
      (natCast_le_actualPrimitiveLengthCount_iff P L I (toModuli ρ) _).mp hThreshold
    exact Nat.not_succ_le_self _ (hSize _ hTuple)

/-- The natural-valued count agrees with the full count in a bounded window. -/
theorem cast_actualPrimitiveLengthCount_toNat
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)
    (I : Set ℝ) (hI : BddAbove I) (x : Moduli P L) :
    ((actualPrimitiveLengthCount P L I x).toNat : ℕ∞) = actualPrimitiveLengthCount P L I x :=
  ENat.natCast_toNat (actualPrimitiveLengthCount_ne_top_of_bddAbove P L I hI x)

theorem measurable_actualPrimitiveLengthCount_toNat
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)
    (I : Set ℝ) (hI : IsOpen I) :
    Measurable (fun x : Moduli P L => (actualPrimitiveLengthCount P L I x).toNat) :=
  (measurable_of_countable ENat.toNat).comp (measurable_actualPrimitiveLengthCount P L I hI)

end WP.V5.Local.BorderedWP
