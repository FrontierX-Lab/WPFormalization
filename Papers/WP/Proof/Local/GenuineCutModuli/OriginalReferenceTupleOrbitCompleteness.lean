import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRecognition

/-! Geometric sewing identifies actual original reference tuples with the
same complete labelled cut descriptor inside one original marking orbit. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 820000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.OppositeRegluing
open WP.Geometry.HyperbolicCusps

section ReferenceGeometry

variable (R : CofiniteSurfaceGroup) {n r : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b c : Fin r → PSLAxis R.val) (hb : IsSimpleCut R.val b) (hc' : IsSimpleCut R.val c)
local notation "Γ" => R.val
local notation "Δ" => l.group
local notation "κ" => prescribedNativeTuple Γ l b
local notation "η" => prescribedNativeTuple Γ l c
local notation "hκ" => prescribedNativeTuple_simple_disjoint Γ l b hb
local notation "hη" => prescribedNativeTuple_simple_disjoint Γ l c hc'
local notation "hf" => actual_reference_native_finite_area R l
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData Δ κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
local notation "E" => cutData Δ η (hη).1 (hη).2.1 (hη).2.2 hf β

private theorem actual_native_positive_cusps_give_geometric_marking
    (F : ℍ ≃ₜ ℍ) (N : Δ ≃* Δ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (d : Δ) (z : ℍ), F (d • z) = N d • F z)
    (hCusp : ∀ j : Fin n, ∃ d : Δ,
      N (positiveCuspPrimitive Δ (β j)) = d*positiveCuspPrimitive Δ (β j)*d⁻¹) :
    GeometricMarkingChange P (l.equivalence.symm.trans (N.trans l.equivalence)) := by
  let T := l.equivalence
  have hC (j : Fin n) : ∃ d : Δ,
      N (T.symm ((P).generator j)) = d*(T.symm ((P).generator j))*d⁻¹ := by
    let p := peripheralPrimitive Γ l P j
    let q := cuspClassPrimitive Δ (β j)
    let qPlus := positiveCuspPrimitive Δ (β j)
    have hRel : Quotient.mk (parabolicCuspSetoid Δ) p = Quotient.mk (parabolicCuspSetoid Δ) q :=
      (Quotient.out_eq (β j)).symm
    have hRep : ∃ d : Δ, qPlus = d*q.val*d⁻¹ ∨ qPlus = d*q.val⁻¹*d⁻¹ := by
      refine ⟨1,?_⟩
      by_cases hp : 0 < cuspClassShift Δ (β j)
      · exact Or.inl (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
      · exact Or.inr (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
    have hPos : ∃ d : Δ, N qPlus = d*(if false then qPlus⁻¹ else qPlus)*d⁻¹ := hCusp j
    have hQ := conjugacy_reversal_independent_of_representative N q.val qPlus false hRep hPos
    have hP := conjugacy_reversal_independent_of_representative N p.val q.val false
      ((parabolicCuspClass_eq_iff Δ p q).mp hRel) hQ
    exact hP
  refine ⟨fun j => ?_,F,hF,fun d z => ?_⟩
  · obtain ⟨d,hd⟩ := hC j
    refine ⟨T d,?_⟩
    change T (N (T.symm ((P).generator j))) = _
    rw [hd,map_mul,map_mul,map_inv,T.apply_symm_apply]
  · let c := T.symm d
    have hA := lift_action Γ l c z
    have hB := lift_action Γ l (N c) (F z)
    change F ((d : PSL2) • z) = (T (N c) : PSL2) • F z
    rw [hB]
    change F ((d : PSL2) • z) = N c • F z
    rw [← hAct c]
    apply congrArg F
    rw [show d = l.equivalence c from (T.apply_symm_apply d).symm]
    exact hA

omit [DiscreteTopology l.group] in
private theorem native_canonical_axis_unoriented_word
    (a : PSLAxis Γ) :
    referenceWordClass (nativeReferencePSLAxis Γ l (Classes.classOf Δ (nativePrimitiveAxis Γ l a))).deck =
      referenceWordClass a.deck := by
  let p := nativePrimitiveAxis Γ l a
  let q := Classes.representative Δ (Classes.classOf Δ p)
  let T := (deckEquiv Δ).symm.trans l.equivalence
  have hp : T p.deck = a.deck := by
    change l.equivalence ((deckEquiv Δ).symm ((deckEquiv Δ) (l.equivalence.symm a.deck))) = _
    rw [(deckEquiv Δ).symm_apply_apply,l.equivalence.apply_symm_apply]
  have hq : T q.deck = (nativeReferencePSLAxis Γ l (Classes.classOf Δ p)).deck := rfl
  have hClass : Classes.classOf Δ q = Classes.classOf Δ p := Classes.class_representative Δ _
  obtain ⟨d,hd | hd⟩ := (Classes.class_eq_iff Δ q p).mp hClass
  · exact (referenceWordClass_eq_iff _ _).mpr ⟨T d,Or.inl (by
      simpa only [map_mul,map_inv,hp,hq] using congrArg T hd)⟩
  · exact (referenceWordClass_eq_iff _ _).mpr ⟨T d,Or.inr (by
      simpa only [map_mul,map_inv,hp,hq] using congrArg T hd)⟩

/-- The actual reference tuples with the same cut description are in one
geometric marking orbit, with only the genuine vertex reference pants. -/
theorem original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
    (M : GeometricMarkingGroup P) (a : (D).Isomorphism E)
    (hReference : ∀ v : Fin (D).components,
      ∃ (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val ((D).boundaryCount v)),
        Nonempty (ReferencePants R₀ P₀ ((D).genus v))) :
    ∃ k : MappingClass P M, ∀ i,
      k • referenceWordClass (b i).deck = referenceWordClass (c i).deck := by
  obtain ⟨H,F,N,hF,hProj,hAct,hAxes,_,hCusp⟩ :=
    exists_marked_original_regluing_with_reference_pants Δ Δ κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
      η (hη).1 (hη).2.1 (hη).2.2 hf β a hReference
  let f := l.equivalence.symm.trans (N.trans l.equivalence)
  have hGeo : GeometricMarkingChange P f := actual_native_positive_cusps_give_geometric_marking R P l F N hF hAct hCusp
  let q : (M).geometricAut := ⟨f,((M).geometric_mem f).mpr hGeo⟩
  refine ⟨mappingClassOf P M q,fun i => ?_⟩
  let u := nativeReferencePSLAxis Γ l (κ i)
  let v := nativeReferencePSLAxis Γ l (η i)
  let U := Classes.representative Δ (κ i)
  obtain ⟨δ,hWord⟩ := original_oriented_seam_deck_readout Δ Δ (κ i) (η i) (a.flip i) F N hAct
    (fun t => (hProj (U.axis t)).trans (hAxes i t))
  have hCan : referenceWordClass (f u.deck) = referenceWordClass v.deck := by
    symm
    apply (referenceWordClass_eq_iff _ _).mpr
    refine ⟨l.equivalence δ,?_⟩
    have h := congrArg l.equivalence hWord
    have hu : f u.deck = l.equivalence (N ((deckEquiv Δ).symm U.deck)) := by
      change l.equivalence (N (l.equivalence.symm (l.equivalence ((deckEquiv Δ).symm U.deck)))) = _
      rw [l.equivalence.symm_apply_apply]
    have hv : v.deck = l.equivalence ((deckEquiv Δ).symm (Classes.representative Δ (η i)).deck) := rfl
    change f u.deck = _ ∨ f u.deck = _
    rw [hu,hv]
    cases he : a.flip i
    · exact Or.inl (by simpa only [he,Bool.false_eq_true,ite_false,map_mul,map_inv] using h)
    · exact Or.inr (by simpa only [he,ite_true,map_mul,map_inv] using h)
  have hU : referenceWordClass u.deck = referenceWordClass (b i).deck :=
    native_canonical_axis_unoriented_word R l (b i)
  have hV : referenceWordClass v.deck = referenceWordClass (c i).deck :=
    native_canonical_axis_unoriented_word R l (c i)
  rw [← hU,markingClassOf_referenceWordClass]
  exact hCan.trans hV

end ReferenceGeometry

universe u v w
variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource B) {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b c : Fin r → PSLAxis S.reference.val) (hb : IsSimpleCut S.reference.val b) (hc' : IsSimpleCut S.reference.val c)
local notation "Γ" => S.reference.val
local notation "Δ" => l.group
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "κ" => prescribedNativeTuple Γ l b
local notation "η" => prescribedNativeTuple Γ l c
local notation "hκ" => prescribedNativeTuple_simple_disjoint Γ l b hb
local notation "hη" => prescribedNativeTuple_simple_disjoint Γ l c hc'
local notation "hf" => actual_reference_native_finite_area S.reference l
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData Δ κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
local notation "E" => cutData Δ η (hη).1 (hη).2.1 (hη).2.2 hf β

include W₀ in
/-- Two actual original ordered tuples with isomorphic labelled native
cut descriptors lie in one original geometric marking orbit. -/
theorem original_reference_tuples_same_orbit_of_native_cut_isomorphism
    (a : (D).Isomorphism E) :
    ∃ k : MappingClass P M, ∀ i,
      k • referenceWordClass (b i).deck = referenceWordClass (c i).deck := by
  have st := native_marked_vertex_stable Δ κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
  apply original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
    S.reference P l b c hb hc' M a
  intro v
  let Q := W₀.typeData ((D).genus v) ((D).boundaryCount v) (st v)
  exact ⟨Q.reference,Q.referencePeripheral,⟨Q.pants⟩⟩

end WP.V5.GenuineChildCut
