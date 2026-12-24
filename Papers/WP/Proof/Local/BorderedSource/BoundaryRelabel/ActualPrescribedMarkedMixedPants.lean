import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReflectionFullPantsTopology
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedMixedPantsFromEscapingEnds
import Papers.WP.Proof.Spectral.Funnel.MarkedTopology.ThreeEndedReference
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.ParabolicPowers
import Papers.WP.Proof.Local.ActualCutComponentFamily.Relabel
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice

/-! A prescribed mixed original trinion admits a genuinely oriented marked
point, with the same literal physical labels for every mixture of ends. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CoreMarking WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.BasedCarrier (IsAxial axisSet axisSet_eq_range)
open WP.V5.BoundaryRelabelProposal WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Local.CuspLabels WP.V5.CutComponentFamily
open WP.V5.Stage1.NativePantsCatalogue
open WP.V5.Spectral.MixedPeripheralProof (parabolic_conjugate)
open WP.V5.Task2.CriticalMoving.Joint (liftForward liftForward_bijective liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain Axial Axial.Classification
open WP.Geometry.HyperbolicCusps

private theorem effective_reflection_pants_cusps_exact
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (f : FreeGroup Bool ≃* Δ)
    (L : Fin 3 → ℝ)
    (s : {i : Fin 3 // L i = 0} ≃ ParabolicCuspClass Δ)
    (hs : ∀ i, ∃ γ : primitiveParabolics Δ, γ.val = f (prescribedPantsEndWords i.val) ∧
      s i = Quotient.mk (parabolicCuspSetoid Δ) γ)
    (b : Deck (effectiveReflectionPantsSurface Δ f)) :
    let l := effectiveReflectionDeck_lift Δ
    IsParabolicPSL (b : PSL2) ↔
      ∃ i : Fin 3, L i = 0 ∧ PowerClass (l.equivalence (f (prescribedPantsEndWords i))) b := by
  let T := effectiveReflectionPantsSurface Δ f
  let l : SL2Lift (Deck T) := effectiveReflectionDeck_lift Δ
  let : DiscreteTopology l.group := (show DiscreteTopology Δ from inferInstance)
  let : IsCancelSMul l.group ℍ := (show IsCancelSMul Δ ℍ from inferInstance)
  change IsParabolicPSL (b : PSL2) ↔
    ∃ i : Fin 3, L i = 0 ∧ PowerClass (l.equivalence (f (prescribedPantsEndWords i))) b
  constructor
  · intro hPar
    obtain ⟨g,rfl⟩ := l.equivalence.surjective b
    have hne : g ≠ 1 := by
      intro h
      exact parabolic_deck_ne_one T (l.equivalence g) hPar (by rw [h,map_one])
    have ht := (lift_parabolic_iff T l g hne).mp hPar
    obtain ⟨δ,m,hm,hg,hδ,hPrim,_⟩ := exists_actual_parabolic_root Δ g hne ht
    have hδNe : δ ≠ 1 := by
      intro h
      exact hne (by simpa only [h,one_pow] using hg)
    let c : primitiveParabolics Δ := ⟨δ,hδNe,hδ,hPrim⟩
    obtain ⟨i,hi⟩ := s.surjective (Quotient.mk (parabolicCuspSetoid Δ) c)
    obtain ⟨γ,hγ,hClass⟩ := hs i
    obtain ⟨q,hq | hq⟩ := (parabolicCuspClass_eq_iff Δ γ c).mp (hClass.symm.trans hi)
    all_goals
      have hConj : pslConjugateOrInverse (l.equivalence (f (prescribedPantsEndWords i.val)))
          (l.equivalence δ) := by
        refine ⟨l.equivalence q,?_⟩
        rw [←hγ]
        first
        | exact Or.inl (by simpa only [c,map_mul,map_inv] using congrArg l.equivalence hq)
        | exact Or.inr (by simpa only [c,map_mul,map_inv] using congrArg l.equivalence hq)
      have hPower : PowerClass (l.equivalence δ) (l.equivalence g) := by
        refine ⟨1,(m : ℤ),by exact_mod_cast hm.ne',?_⟩
        rw [one_mul,inv_one,mul_one,zpow_natCast,←map_pow,hg]
      exact ⟨i.val,i.property,(powerClass_of_conjugateOrInverse _ _ _ hConj).mp hPower⟩
  · rintro ⟨i,hi,q,m,hm,hb⟩
    obtain ⟨γ,hγ,_⟩ := hs ⟨i,hi⟩
    have hPar := primitive_parabolic_zpow T l γ m hm
    rw [map_zpow,hγ] at hPar
    rw [hb,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_zpow]
    exact parabolic_conjugate (q : PSL2) _ hPar

set_option maxHeartbeats 1800000 in
-- Both end catalogues deliberately remain on the same prescribed stock matrices.
/-- Any original reference pants and nonnegative prescribed triple with
a positive first cuff have a genuine marked point on their exact slice. -/
theorem exists_actual_prescribed_marked_mixed_pants_first_positive
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0)
    (ell₀ ell₁ ell₂ : ℝ) (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    Nonempty (BorderedWP.MarkedRepresentation P ![ell₀,ell₁,ell₂]) := by
  let L : Fin 3 → ℝ := ![ell₀,ell₁,ell₂]
  have hL (i : Fin 3) : 0 ≤ L i := by
    fin_cases i
    · exact h₀.le
    · exact h₁
    · exact h₂
  obtain ⟨Δ,f,hD,hF,hLabels,B,hDom,hDeck,hEuler,hArea,hCu,hBd,hGenus,hEnds⟩ :=
    exists_prescribed_pants_marked_core ell₀ ell₁ ell₂ h₀ h₁ h₂
  let : DiscreteTopology Δ := hD
  let : IsCancelSMul Δ ℍ := hF
  let T := effectiveReflectionPantsSurface Δ f
  let l : SL2Lift (Deck T) := effectiveReflectionDeck_lift Δ
  let : DiscreteTopology l.group := (show DiscreteTopology Δ from inferInstance)
  let : IsCancelSMul l.group ℍ := (show IsCancelSMul Δ ℍ from inferInstance)
  let d (i : Fin 3) := f (prescribedPantsEndWords i)
  let C := CoreCover.coreDomain (effectiveReflectionDeck Δ)
  have hCount : Nat.card (ParabolicCuspClass Δ) +
      Nat.card (ConnectedComponents (boundary Δ C)) = 3 := by rwa [←hCu,←hBd]
  have hPrimitive (i : Fin 3) := (hLabels i).2.2.2.1
  have hEscape (i : Fin 3) := (hLabels i).2.2.2.2
  obtain ⟨s,_,hs,_⟩ := effectiveReflectionDeck_physical_end_catalogue Δ f L hL
    (fun i => (hLabels i).1) hPrimitive hEscape hCount
  obtain ⟨U⟩ := reference_pants03_homeomorphic R P E
  obtain ⟨V⟩ := effectiveReflectionDeck_complete_pants_topology Δ f hCount
  let J := U.trans (V.symm.trans (liftHomeomorph T l))
  have hDistinct (i j : Fin 3) (hij : i ≠ j) :
      ¬ pslConjugateOrInverse (l.equivalence (d i)) (l.equivalence (d j)) := by
    let e := f.trans l.equivalence
    have he (i : Fin 3) : l.equivalence (d i) = e (prescribedPantsEndWords i) := rfl
    rintro ⟨q,hq | hq⟩
    · rw [he,he] at hq
      apply prescribedPantsEndWords_distinct_unoriented i j hij (e.symm q)
      exact Or.inl (by simpa only [map_mul,map_inv,e.symm_apply_apply] using
        (congrArg e.symm hq).symm)
    · rw [he,he] at hq
      apply prescribedPantsEndWords_distinct_unoriented i j hij (e.symm q)
      exact Or.inr (by simpa only [map_mul,map_inv,e.symm_apply_apply] using
        (congrArg e.symm hq).symm)
  obtain ⟨hInterior,hGeo,hCoreArea,hFr⟩ := effectiveReflectionDeck_core_geometry Δ f
  have hAreaT : BorderedWP.convexCoreArea T ≠ ⊤ := by
    have he : liftForward T l '' imageDomain Δ C = BorderedWP.convexCoreRegion T := by
      unfold imageDomain BorderedWP.convexCoreRegion
      rw [image_image]
      rfl
    have hPre : liftForward T l ⁻¹' BorderedWP.convexCoreRegion T = imageDomain Δ C := by
      rw [←he,preimage_image_eq _ (liftForward_bijective T l).injective]
    have h := (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving T l).measure_preimage
      (WP.V5.Spectral.QuotientConjugacyProof.measurableSet_convexCoreRegion T).nullMeasurableSet
    rw [hPre] at h
    exact h.symm.trans_ne hCoreArea
  have hWall (i : Fin 3) (hi : 0 < L i) :
      IsAxial (l.equivalence (d i) : PSL2) ∧
      physicalLength (l.equivalence (d i) : PSL2) = L i ∧
      axisSet (l.equivalence (d i) : PSL2) ⊆ frontier C := by
    have hh : 2 < |Matrix.trace (d i).val.val| := by
      change 2 < |Matrix.trace (f (prescribedPantsEndWords i)).val.val|
      rw [(hLabels i).1]
      have hCos := Real.one_lt_cosh.mpr (half_pos hi).ne'
      linarith
    let u := WP.V5.Local.CoreSL.axisToPSL T l (primitiveAxis Δ (d i) hh (hPrimitive i))
    have hu : u.deck = l.equivalence (d i) := by
      change l.equivalence ((deckEquiv Δ).symm (deckEquiv Δ (d i))) = _
      rw [MulEquiv.symm_apply_apply]
    refine ⟨?_,?_,?_⟩
    · rw [←hu]
      exact ⟨u.axis,u.isometry,u.period,u.period_pos,u.translates⟩
    · rw [←l.projects]
      exact (hLabels i).2.1 hi
    · rw [←hu,axisSet_eq_range u.deck u.axis u.isometry u.period u.period_pos u.translates]
      exact effectiveReflectionDeck_escaping_axis_subset_frontier Δ f (d i) hh (hEscape i)
  exact exists_marked_mixed_pants_of_escaping_model R T P l J d hPrimitive hDistinct hEscape
    L hL (effective_reflection_pants_cusps_exact Δ f L s hs) hWall hInterior hAreaT

private theorem nonempty_reference_zero_marked_pants
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) :
    Nonempty (BorderedWP.MarkedRepresentation P (fun _ => 0)) := by
  let rho : Representation R := ⟨(Deck R.val).subtype⟩
  have hRange : rho.hom.range = Deck R.val := Subgroup.range_subtype _
  let hd : DiscreteTopology rho.hom.range := hRange.symm ▸ R.val.property.1
  let ht : TorsionFree rho.hom.range := hRange.symm ▸ R.val.property.2
  have hImage : representationImage R rho hd ht = R.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    ext x
    change x ∈ rho.hom.range ↔ x ∈ Deck R.val
    rw [hRange]
  have hAdm : FN.Admissible P rho := {
    faithful := Subtype.val_injective
    discrete := hd
    torsionFree := ht
    cofinite := hImage.symm ▸ R.property
    typePreserving := fun _ => Iff.rfl
    marking := ⟨Homeomorph.refl ℍ,isotopicToIdentity_refl,fun _ _ => rfl⟩ }
  exact ⟨⟨rho,(WP.V5.Local.BorderedWP.actual_zero_mixedAdmissible_iff P rho).mpr hAdm⟩⟩

/-- Every original labelled trinion length slice contains its actual
oriented marked hyperbolic pants, including the slice with three cusps. -/
theorem exists_actual_prescribed_marked_mixed_pants
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0)
    (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.MarkedRepresentation P L) := by
  classical
  by_cases h : ∃ i, 0 < L i
  · obtain ⟨i,hi⟩ := h
    let s := Equiv.swap 0 i
    let P' := reindexPeripheral P s
    let E' := reindexReferencePants P s E
    have h₀ : 0 < L (s 0) := by simpa only [s,Equiv.swap_apply_left] using hi
    have hvec : ![L (s 0),L (s 1),L (s 2)] = L ∘ s := by
      funext j
      fin_cases j <;> rfl
    obtain ⟨rho⟩ := exists_actual_prescribed_marked_mixed_pants_first_positive R P' E'
      (L (s 0)) (L (s 1)) (L (s 2)) h₀ (hL _) (hL _)
    exact ⟨unindexMarked P s L (hvec ▸ rho)⟩
  · have he : L = fun _ => 0 := funext fun i =>
      le_antisymm (le_of_not_gt (fun hp => h ⟨i,hp⟩)) (hL i)
    rw [he]
    exact nonempty_reference_zero_marked_pants R P

end WP.V5.Local.BorderedSource
