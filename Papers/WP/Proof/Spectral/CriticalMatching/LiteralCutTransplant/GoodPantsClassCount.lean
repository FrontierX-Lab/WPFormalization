import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPants
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.Joint.SourceBundle
import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Catalogue
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple

/-! The actual moving pants catalogue can be counted without selecting a
marked fundamental domain. Actual primitive deck elements are deduplicated
using unoriented conjugacy in the same full source group. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.DeckPathBorel
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial Axial.Classification Axial.PrimitiveRoots
open WP.External.HyperbolicPacking

/-- Native representatives of actual unoriented closed primitive geodesics. -/
abbrev NativeAxialPrimitive (Γ : SurfaceGroup) :=
  {a : PSL2 // IsPrimitiveIn Γ.val.group a ∧ IsAxial a}

section AxialClass

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]

private def nativeAxialLift (a : NativeAxialPrimitive Γ) : l.group :=
  l.equivalence.symm ⟨a.val,a.property.1.1⟩

omit [IsCancelSMul l.group ℍ] in
private theorem nativeAxialLift_projects (a : NativeAxialPrimitive Γ) :
    (l.equivalence (nativeAxialLift Γ l a) : PSL2) = a.val := by
  simp only [nativeAxialLift,MulEquiv.apply_symm_apply]

private def nativeAxialAxis (a : NativeAxialPrimitive Γ) : PrimitiveAxis (DeckGroup l.group) univ :=
  let d := nativeAxialLift Γ l a
  let he := (l.projects d).trans (nativeAxialLift_projects Γ l a)
  let hp := (primitiveIn_iff (Deck Γ) l d).mp ((nativeAxialLift_projects Γ l a).symm ▸ a.property.1)
  primitiveAxis l.group d ((isAxial_mk_iff (d : SL(2,ℝ))).mp (he ▸ a.property.2)) hp.2

/-- The actual primitive class associated with the given deck element. -/
def nativeAxialClass (a : NativeAxialPrimitive Γ) : Classes.Primitive l.group :=
  Classes.classOf l.group (nativeAxialAxis Γ l a)

theorem nativeAxialClass_eq_iff (a b : NativeAxialPrimitive Γ) :
    nativeAxialClass Γ l a = nativeAxialClass Γ l b ↔ cuspConjugate Γ a.val b.val := by
  let e := (deckEquiv l.group).symm.trans l.equivalence
  have hE (c : NativeAxialPrimitive Γ) : (e (nativeAxialAxis Γ l c).deck : PSL2) = c.val := by
    change (l.equivalence ((deckEquiv l.group).symm
      (deckEquiv l.group (nativeAxialLift Γ l c))) : PSL2) = c.val
    rw [MulEquiv.symm_apply_apply,nativeAxialLift_projects]
  rw [nativeAxialClass,nativeAxialClass,Classes.class_eq_iff]
  constructor
  · rintro ⟨g,h | h⟩
    · refine ⟨(e g : PSL2),(e g).property,Or.inl ?_⟩
      simpa only [hE,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] using
        congrArg (fun z => (e z : PSL2)) h
    · refine ⟨(e g : PSL2),(e g).property,Or.inr ?_⟩
      simpa only [hE,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv] using
        congrArg (fun z => (e z : PSL2)) h
  · rintro ⟨g,hg,h | h⟩
    · refine ⟨e.symm ⟨g,hg⟩,Or.inl (e.injective (Subtype.ext ?_))⟩
      simpa only [hE,map_mul,map_inv,MulEquiv.apply_symm_apply,Subgroup.coe_mul,Subgroup.coe_inv]
        using h
    · refine ⟨e.symm ⟨g,hg⟩,Or.inr (e.injective (Subtype.ext ?_))⟩
      simpa only [hE,map_mul,map_inv,MulEquiv.apply_symm_apply,Subgroup.coe_mul,Subgroup.coe_inv]
        using h

theorem nativeAxialClass_surjective : Function.Surjective (nativeAxialClass Γ l) := by
  intro c
  let d := classDeck l.group c
  let a := l.equivalence d
  have hHyp := classDeck_hyperbolic l.group c
  have hN : d ≠ 1 := by
    intro h
    have hh : |Matrix.trace (d : SL(2,ℝ)).val| = 2 := by
      rw [h]
      norm_num [Matrix.trace,Fin.sum_univ_two]
    exact (lt_irrefl (2 : ℝ)) (hh ▸ hHyp)
  let hA : NativeAxialPrimitive Γ := ⟨a.val,
    (primitiveIn_iff (Deck Γ) l d).mpr ⟨hN,WP.V5.Spectral.ShortCollarSelection.classDeck_primitive l.group c⟩,
    (l.projects d) ▸ (isAxial_mk_iff _).mpr hHyp⟩
  refine ⟨hA,?_⟩
  rw [←Classes.class_representative l.group c,nativeAxialClass,Classes.class_eq_iff]
  have he : (nativeAxialAxis Γ l hA).deck = (Classes.representative l.group c).deck := by
    change deckEquiv l.group (l.equivalence.symm a) = _
    rw [MulEquiv.symm_apply_apply]
    exact (deckEquiv l.group).apply_symm_apply _
  exact he.symm ▸ Classes.relation_refl l.group (nativeAxialAxis Γ l hA)

private theorem nativeAxialAxis_translates (a : NativeAxialPrimitive Γ) (t : ℝ) :
    a.val • (nativeAxialAxis Γ l a).axis t =
      (nativeAxialAxis Γ l a).axis (t + (nativeAxialAxis Γ l a).period) := by
  let u := nativeAxialAxis Γ l a
  rw [←nativeAxialLift_projects Γ l a,lift_action]
  have h := u.translates t
  change (deckEquiv l.group (nativeAxialLift Γ l a)).val (u.axis t) = _ at h
  simpa only [deckEquiv_apply] using h

theorem nativeAxialClass_length (a : NativeAxialPrimitive Γ) :
    Classes.length l.group (nativeAxialClass Γ l a) = pslWaistLength a.val := by
  let u := nativeAxialAxis Γ l a
  rw [nativeAxialClass,Classes.length_classOf]
  exact (pslWaistLength_eq_period a.val u.axis u.isometry u.period u.period_pos
    (nativeAxialAxis_translates Γ l a)).symm

/-- A PSL representative and the original primitive class have the same
full waist trace, with no change in cut support. -/
theorem nativeAxialClass_trace (a : NativeAxialPrimitive Γ) :
    Classes.trace l.group (nativeAxialClass Γ l a) =
      OrbitSurface.projection l.group '' axisSet a.val := by
  let u := nativeAxialAxis Γ l a
  rw [nativeAxialClass,Classes.trace_classOf,
    axisSet_eq_range a.val u.axis u.isometry u.period u.period_pos (nativeAxialAxis_translates Γ l a)]

theorem nativeAxialClass_simple_iff (a : NativeAxialPrimitive Γ) :
    hasSimpleWaistTrace Γ a.val ↔ InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group (nativeAxialClass Γ l a)).axis)
      (Ico 0 (Classes.length l.group (nativeAxialClass Γ l a))) := by
  let u := nativeAxialAxis Γ l a
  let c := nativeAxialClass Γ l a
  let v := Classes.representative l.group c
  have huv : conjugateOrInverse u.deck v.deck :=
    (Classes.class_eq_iff l.group u v).mp (Classes.class_representative l.group c).symm
  have hProj (x y : ℍ) :
      projection Γ x = projection Γ y ↔ OrbitSurface.projection l.group x =
        OrbitSurface.projection l.group y := by
    constructor
    · intro h
      obtain ⟨b,hb⟩ := (projection_eq_iff Γ x y).mp h
      apply (OrbitSurface.projection_eq_iff l.group x y).mpr
      have hLift : (l.equivalence.symm b : SL(2,ℝ)) • x = (b : PSL2) • x := by
        simpa only [MulEquiv.apply_symm_apply] using
          (lift_action (Deck Γ) l (l.equivalence.symm b) x).symm
      exact ⟨l.equivalence.symm b,hLift.trans hb⟩
    · intro h
      obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff l.group x y).mp h
      exact (projection_eq_iff Γ x y).mpr ⟨l.equivalence b,(lift_action (Deck Γ) l b x).trans hb⟩
  have hI : InjOn (projection Γ ∘ u.axis) (Ico 0 u.period) ↔
      InjOn (OrbitSurface.projection l.group ∘ u.axis) (Ico 0 u.period) :=
    ⟨fun h _ hx _ hy he => h hx hy ((hProj _ _).mpr he),
      fun h _ hx _ hy he => h hx hy ((hProj _ _).mp he)⟩
  exact (hasSimpleWaistTrace_iff_proj_injective Γ a.val a.property.1.1 u.axis u.isometry
    u.period u.period_pos (nativeAxialAxis_translates Γ l a)).trans
    (hI.trans (WP.V5.Stage1.PrimitiveTransport.rawAxis_injOn_iff_of_relation l.group u v huv))

end AxialClass

section WPCount

open WP.External WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H} (AC : AmbientCurveCompatibility A T)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
  (B : SourceBundle A AC.complete_domain) (l : SL2Lift (sourceDeck (A.model g n X).surface))

local instance : IsCancelSMul l.group ℍ := source_lift_free (A.model g n X).surface l

private def originalCurveEquiv : H.Primitive g n X ≃ Classes.Primitive l.group :=
  (A.primitiveEquiv g n X).trans
    (primitiveEquiv (A.model g n X).surface (AC.complete_domain g n X)
      (A.model g n X).curves l)

/-- Reading a native axial element returns its actual primitive in the
original WP leaf, with the same unoriented equivalence as the paper. -/
def originalCurveOfNative (a : NativeAxialPrimitive (B.group g n hs X)) : H.Primitive g n X :=
  (originalCurveEquiv AC X l).symm (nativeAxialClass (B.group g n hs X) l a)

theorem originalCurveOfNative_eq_iff (a b : NativeAxialPrimitive (B.group g n hs X)) :
    originalCurveOfNative AC hs X B l a = originalCurveOfNative AC hs X B l b ↔
      cuspConjugate (B.group g n hs X) a.val b.val :=
  (originalCurveEquiv AC X l).symm.injective.eq_iff.trans
    (nativeAxialClass_eq_iff (B.group g n hs X) l a b)

theorem originalCurveOfNative_surjective : Function.Surjective (originalCurveOfNative AC hs X B l) :=
  (originalCurveEquiv AC X l).symm.surjective.comp
    (nativeAxialClass_surjective (B.group g n hs X) l)

theorem originalCurveOfNative_cut_class (a : NativeAxialPrimitive (B.group g n hs X)) :
    primitiveEquiv (A.model g n X).surface (AC.complete_domain g n X) (A.model g n X).curves l
      (A.primitiveEquiv g n X (originalCurveOfNative AC hs X B l a)) =
        nativeAxialClass (B.group g n hs X) l a :=
  (originalCurveEquiv AC X l).apply_symm_apply _

theorem originalCurveOfNative_length (a : NativeAxialPrimitive (B.group g n hs X)) :
    H.length (originalCurveOfNative AC hs X B l a) = pslWaistLength a.val := by
  let γ := originalCurveOfNative AC hs X B l a
  have he : originalCurveEquiv AC X l γ = nativeAxialClass (B.group g n hs X) l a :=
    (originalCurveEquiv AC X l).apply_symm_apply _
  have hlen := primitiveEquiv_length (A.model g n X).surface (AC.complete_domain g n X)
    (A.model g n X).curves l (A.primitiveEquiv g n X γ)
  change Classes.length l.group (originalCurveEquiv AC X l γ) = _ at hlen
  change H.length γ = _
  exact ((A.length_eq g n X γ).symm.trans hlen.symm).trans
    (he.symm ▸ nativeAxialClass_length (B.group g n hs X) l a)

/-- Borel simplicity of the PSL representative is the paper's original
simple waist criterion. -/
theorem originalCurveOfNative_simple_iff (a : NativeAxialPrimitive (B.group g n hs X)) :
    H.simple (originalCurveOfNative AC hs X B l a) ↔ hasSimpleWaistTrace (B.group g n hs X) a.val := by
  let γ := originalCurveOfNative AC hs X B l a
  have he : originalCurveEquiv AC X l γ = nativeAxialClass (B.group g n hs X) l a :=
    (originalCurveEquiv AC X l).apply_symm_apply _
  have h := WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simpleTrace_iff (A.model g n X)
    (AC.complete_domain g n X) l (A.primitiveEquiv g n X γ)
  change SimpleTrace (A.model g n X) (A.primitiveEquiv g n X γ) ↔
    InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group
      (originalCurveEquiv AC X l γ)).axis) (Ico 0 (Classes.length l.group (originalCurveEquiv AC X l γ))) at h
  rw [he] at h
  exact ((AC.simple_iff g n X γ).trans h).trans (nativeAxialClass_simple_iff (B.group g n hs X) l a).symm

/-- Decoding a deck label preserves the original projected waist pointwise
under the fixed source isometry. -/
theorem originalCurveOfNative_trace (a : NativeAxialPrimitive (B.group g n hs X)) :
    let _ := source_lift_discrete (A.model g n X).surface l
    CoherentLift.sourceIsometry (A.model g n X).surface (AC.complete_domain g n X) l ''
        (OrbitSurface.projection l.group '' axisSet a.val) =
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (originalCurveOfNative AC hs X B l a)) := by
  let _ := source_lift_discrete (A.model g n X).surface l
  let γ := originalCurveOfNative AC hs X B l a
  let Q := A.model g n X
  let e := CoherentLift.sourceIsometry Q.surface (AC.complete_domain g n X) l
  have he : originalCurveEquiv AC X l γ = nativeAxialClass (B.group g n hs X) l a :=
    (originalCurveEquiv AC X l).apply_symm_apply _
  have hTrace := primitiveEquiv_trace Q.surface (AC.complete_domain g n X)
    Q.curves l (A.primitiveEquiv g n X γ)
  change e '' Classes.trace l.group (originalCurveEquiv AC X l γ) = _ at hTrace
  change e '' (OrbitSurface.projection l.group '' axisSet a.val) = _
  rw [he] at hTrace
  exact (congrArg (fun S => e '' S) (nativeAxialClass_trace (B.group g n hs X) l a).symm).trans hTrace

variable (Cuts : ActualCutRealizationData A T AC.complete_domain) (hg : 1 ≤ g)
variable (L : (Y : G.Moduli g n (fun _ => 0)) → SL2Lift (sourceDeck (A.model g n Y).surface))

/-- Any exact Borel recognition test for the retained original primitive
classes yields Borel counts on the original WP moduli. The finite deck
tuple removes all repeated conjugates and both orientations, without a
Borel choice of marking or representatives. -/
theorem measurable_originalMovingGoodBin_card_of_native_event (S R : ℝ) (I : Set ℝ)
    (E : Set (SurfaceGroup × PSL2)) (hE : MeasurableSet E)
    (hMatch : ∀ (Y : G.Moduli g n (fun _ => 0)) (a : PSL2),
      (B.group g n hs Y,a) ∈ E ↔
        ∃ ha : IsPrimitiveIn (B.group g n hs Y).val.group a ∧ IsAxial a,
          originalCurveOfNative AC hs Y B (L Y) ⟨a,ha⟩ ∈
            originalMovingGoodBin AC Cuts hg Y S (L Y) R I) :
    Measurable (fun Y : G.Moduli g n (fun _ => 0) =>
      (originalMovingGoodBin AC Cuts hg Y S (L Y) R I).card) := by
  let Ω := G.Moduli g n (fun _ => 0)
  let Γ (Y : Ω) := B.group g n hs Y
  let C (Y : Ω) := originalMovingGoodBin AC Cuts hg Y S (L Y) R I
  have hΓ : Measurable Γ := (B.measurableGroup g n hs).subtype_mk
  apply measurable_of_Ici
  intro k
  let A : Set (Ω × (Fin k → PSL2)) := {p |
    (∀ i, (Γ p.1,p.2 i) ∈ E) ∧ Pairwise fun i j => ¬ cuspConjugate (Γ p.1) (p.2 i) (p.2 j)}
  have hAll : MeasurableSet {p : Ω × (Fin k → PSL2) | ∀ i, (Γ p.1,p.2 i) ∈ E} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => hE.preimage
      ((hΓ.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hPair : MeasurableSet {p : Ω × (Fin k → PSL2) |
      Pairwise fun i j => ¬ cuspConjugate (Γ p.1) (p.2 i) (p.2 j)} := by
    simp only [Pairwise,ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    have hMap : Measurable (fun p : Ω × (Fin k → PSL2) => (Γ p.1,(p.2 i,p.2 j))) :=
      (hΓ.comp measurable_fst).prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    exact (measurableSet_cuspConjugate.preimage hMap).compl
  have hA : MeasurableSet A := hAll.inter hPair
  have he : (fun Y => (C Y).card) ⁻¹' Ici k =
      {Y : Ω | ∃ a : Fin k → PSL2, (∀ i, a i ∈ (Γ Y).val.group) ∧ (Y,a) ∈ A} := by
    ext Y
    change k ≤ (C Y).card ↔ _
    constructor
    · intro hk
      let τ : Fin k → C Y := fun i => (C Y).equivFin.symm (Fin.castLE hk i)
      have hinj : Function.Injective τ := (C Y).equivFin.symm.injective.comp (Fin.castLE_injective hk)
      have h (i : Fin k) :
          ∃ a : NativeAxialPrimitive (Γ Y), originalCurveOfNative AC hs Y B (L Y) a = (τ i).val :=
        originalCurveOfNative_surjective AC hs Y B (L Y) (τ i).val
      choose a ha using h
      refine ⟨fun i => (a i).val,fun i => (a i).property.1.1,?_,?_⟩
      · intro i
        exact (hMatch Y (a i).val).mpr ⟨(a i).property, (ha i).symm ▸ (τ i).property⟩
      · intro i j hij hconj
        apply hij
        apply hinj
        apply Subtype.ext
        rw [←ha i,←ha j]
        exact (originalCurveOfNative_eq_iff AC hs Y B (L Y) (a i) (a j)).mpr hconj
    · rintro ⟨a,_,hAll,hPair⟩
      have h (i : Fin k) := (hMatch Y (a i)).mp (hAll i)
      choose ha hMem using h
      let τ : Fin k → C Y := fun i => ⟨originalCurveOfNative AC hs Y B (L Y) ⟨a i,ha i⟩,hMem i⟩
      have hinj : Function.Injective τ := by
        intro i j hij
        by_contra hne
        exact hPair hne ((originalCurveOfNative_eq_iff AC hs Y B (L Y) ⟨a i,ha i⟩ ⟨a j,ha j⟩).mp
          (congrArg Subtype.val hij))
      simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective τ hinj
  change MeasurableSet ((fun Y => (C Y).card) ⁻¹' Ici k)
  rw [he]
  exact measurableSet_exists_deckTuple k Γ hΓ A hA

end WPCount
end WP.V5.Stage1.LiteralCutTransplant
