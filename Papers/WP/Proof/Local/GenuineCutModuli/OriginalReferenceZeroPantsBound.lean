import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCompleteBoundedPants
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFrickeArea
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Geometry.ActualParabolicClassTransport

/-! The quantitative cut of the complete zero slice belongs to the
actual marking and reads its original represented physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Local.Statements WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel CompleteFiniteType FiniteCut ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicCusps
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Stage1.DisjointCarriers (original_lift_area_ne_top
  original_convexCoreArea_eq_lift_canonicalArea)

/-- Every actual complete marked representation admits one full reference
cut whose original represented geodesics have uniformly bounded lengths. -/
theorem actual_reference_zero_marked_uniform_pants_cut
    {Q : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem Q.val n}
    (R₀ : ReferencePants Q P g) (st : WP.Stable g n)
    (l : SL2Lift (Deck Q.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (ρ : BorderedWP.MarkedRepresentation P (fun _ => 0)) :
    let r := pantsDimension g n
    let A := 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)
    ∃ a : Fin r → PSLAxis Q.val, IsSimpleCut Q.val a ∧
      ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ (8 : ℝ)^r *
        (A + max 0 (max (2 * (A + 1)) (2 * Real.arcosh (2 + A / (2 * Real.pi))))) := by
  intro r A
  let R := Q.val
  let Γ := BorderedWP.markedImage ρ
  have hAdm := (BorderedWP.actual_zero_mixedAdmissible_iff P ρ.val).mp ρ.property
  let D : CofiniteSurfaceGroup := ⟨Γ,hAdm.cofinite⟩
  let m := surfaceLift Γ
  let : DiscreteTopology m.group := lift_discrete (Deck Γ) m
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul m.group ℍ := lift_free (Deck Γ) m
  let hF : OrbitSurface.area m.group univ ≠ ⊤ := original_lift_area_ne_top D m
  let e := markedReferenceDeckEquiv ρ
  let E := l.equivalence.trans (e.trans m.equivalence.symm)
  have hTrace (p : l.group) (hp : p ≠ 1) :
      |Matrix.trace (p : SL(2, ℝ)).val| = 2 ↔ |Matrix.trace (E p : SL(2, ℝ)).val| = 2 := by
    have hn : E p ≠ 1 := fun he => hp (E.injective (he.trans E.map_one.symm))
    rw [← lift_parabolic_iff_trace R l p hp,← lift_parabolic_iff_trace Γ m _ hn]
    change IsParabolicPSL (l.equivalence p : PSL2) ↔
      IsParabolicPSL (m.equivalence (m.equivalence.symm (e (l.equivalence p))) : PSL2)
    rw [MulEquiv.apply_symm_apply]
    exact (hAdm.typePreserving (l.equivalence p)).symm
  let β := (peripheralCuspClassEquiv R l P).trans (parabolicCuspClassesEquiv_of_groupEquiv E hTrace)
  have hArea : (OrbitSurface.area m.group univ).toReal = A := by
    have h := actual_reference_pants_marked_convex_core_area R₀ st (fun _ => 0) ρ m
    rw [original_convexCoreArea_eq_lift_canonicalArea Γ m,
      BorderedWP.actual_zero_mixed_core_eq_univ P ρ,
      canonicalArea_univ _ _ (univInvariant m.group) isClosed_univ,imageDomain_univ] at h
    exact h
  let S := completeBorderedGeometry m.group hF
  have hCusp : S.cusps = n := (Nat.card_congr β).symm.trans (Nat.card_fin n)
  have hSB : S.boundaries = 0 := completeBorderedGeometry_boundaries_zero m.group hF
  have hEuler : (S.negativeEuler : ℝ) + 2 = 2 * (S.genus : ℝ) + n := by
    have h := S.euler_eq
    rw [hSB,hCusp,add_zero] at h
    exact_mod_cast h
  have hGauss := congrArg ENNReal.toReal S.gauss_bonnet
  change (OrbitSurface.area m.group univ).toReal =
    (ENNReal.ofReal (2 * Real.pi * (S.negativeEuler : ℝ))).toReal at hGauss
  rw [hArea,ENNReal.toReal_ofReal (by positivity)] at hGauss
  have hGenus : S.genus = g := by
    have hReal : (S.genus : ℝ) = g := by
      dsimp [A] at hGauss
      nlinarith only [hGauss,hEuler,Real.pi_pos]
    exact_mod_cast hReal
  obtain ⟨F,hCard,hSimple,hDisj,hBound⟩ := exists_actual_complete_bounded_pants_cut m.group hF β
  have hGenus' : (completeBorderedGeometry m.group hF).genus = g := hGenus
  have hCard' : F.card = r := by simpa only [hGenus'] using hCard
  let f : Fin r ≃ F := (Finset.equivFinOfCardEq hCard').symm
  let c : Fin r → Classes.Primitive m.group := fun i => (f i).val
  let b := nativeReferencePSLAxis Γ m ∘ c
  have hb : IsSimpleCut Γ b := nativeReferencePSLAxes_simple Γ m c
    (fun i => hSimple _ (f i).property) (fun i j hij =>
      hDisj _ (f i).property _ (f j).property (fun h => hij (f.injective (Subtype.ext h))))
  obtain ⟨J,_,hJ⟩ := ρ.property.marking
  have hInv (d : Deck Γ) (z : ℍ) :
      J.symm ((d : PSL2) • z) = (e.symm d : PSL2) • J.symm z := by
    apply J.injective
    rw [J.apply_symm_apply,hJ]
    change (d : PSL2) • z = (e (e.symm d) : PSL2) • J (J.symm z)
    rw [e.apply_symm_apply,J.apply_symm_apply]
  have hAx (i : Fin r) : IsAxial (e.symm (b i).deck : PSL2) := by
    let d := e.symm (b i).deck
    have hne : (d : PSL2) ≠ 1 := by
      intro h
      have he : d = 1 := Subtype.ext h
      have hb₀ : (b i).deck = 1 := by
        simpa only [d,e.apply_symm_apply,map_one] using congrArg e he
      exact axial_ne_one ⟨(b i).axis,(b i).isometry,(b i).period,(b i).period_pos,
        (b i).translates⟩ (congrArg (fun q : Deck Γ => (q : PSL2)) hb₀)
    by_contra h
    have hp := (parabolic_iff_not_axial_of_deck R _ d.property hne).mpr h
    have hP := (hAdm.typePreserving d).mpr hp
    change IsParabolicPSL (e (e.symm (b i).deck) : PSL2) at hP
    rw [e.apply_symm_apply] at hP
    exact (parabolic_not_axial hP) ⟨(b i).axis,(b i).isometry,(b i).period,
      (b i).period_pos,(b i).translates⟩
  obtain ⟨a,ha,hCut⟩ := exists_geometrically_transported_simple_axes Γ R b hb e.symm J.symm hInv hAx
  refine ⟨a,hCut,fun i => ?_⟩
  have hWord : ρ.val.hom (a i).deck = ((b i).deck : PSL2) := by
    change (e (a i).deck : PSL2) = _
    rw [ha,e.apply_symm_apply]
  rw [hWord]
  change sInf (range (fun z : ℍ => dist z (((b i).deck : PSL2) • z))) ≤ _
  rw [← psl_period_eq_translationLength _ (b i).axis (b i).isometry (b i).period
    (b i).period_pos (b i).translates]
  change Classes.length m.group (c i) ≤ _
  have h := hBound _ (f i).property
  simpa only [hArea,hGenus'] using h

end WP.V5.GenuineChildCut
