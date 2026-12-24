import Papers.WP.Proof.Local.GenuineCutModuli.MarkedRegluingAlongDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedSeamDeckReadout
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceOrderedCutOrientation
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeTuple

/-! A genuine flip of the actual ordered reference descriptor is realized
by an original geometric marking in the unoriented tuple stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge ConvexDomain GlobalFactory
open PhysicalCuspLabels WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "z" c:max => GlobalFactory.lift Δ F ((componentEquiv Δ κ hi hs hd hf β).symm c)

/-- The exact original actual component has stable genus and total
marked cusp plus physical boundary count. -/
theorem native_marked_vertex_stable (c : Fin (D).components) : WP.Stable ((D).genus c) ((D).boundaryCount c) := by
  let hz := lift_mem Δ F ((componentEquiv Δ κ hi hs hd hf β).symm c)
  let Γ := pieceGroup Δ F (z c)
  let C := pieceDomain Δ F (z c)
  let := finite_cut_boundary_components Δ F hS hD (z c) hz
  let := finite_finiteCutCuspClasses Δ F (z c) hz hf
  have hCard : (D).boundaryCount c = Nat.card (ConnectedComponents (boundary Γ C)) + Nat.card (ParabolicCuspClass Γ) :=
    Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr
      (nativeMarkedBoundaryDescriptorEquiv Δ κ hi hs hd hf β c).symm).trans Nat.card_sum)
  have h := OriginalBD.geometric_stability Δ F (z c) hz hf hS hD
  change 2 < 2 * ((D).genus c) + Nat.card (ParabolicCuspClass Γ) + Nat.card (ConnectedComponents (boundary Γ C)) at h
  change 2 < 2 * ((D).genus c) + (D).boundaryCount c
  rw [hCard]
  omega

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Local.MarkedReference
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut OppositeRegluing
open WP.Geometry.HyperbolicCusps

theorem conjugacy_reversal_independent_of_representative {G : Type*} [Group G]
    (M : G ≃* G) (p q : G) (flip : Bool)
    (h : ∃ a : G, q = a*p*a⁻¹ ∨ q = a*p⁻¹*a⁻¹)
    (hM : ∃ a : G, M q = a*(if flip then q⁻¹ else q)*a⁻¹) :
    ∃ a : G, M p = a*(if flip then p⁻¹ else p)*a⁻¹ := by
  obtain ⟨a,ha | ha⟩ := h <;> obtain ⟨d,hd⟩ := hM
  · have he : M p = (M a)⁻¹ * M q * M a := by rw [ha,map_mul,map_mul,map_inv]; group
    refine ⟨(M a)⁻¹*d*a,?_⟩
    rw [he,hd]
    cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [ha] <;> group
  · have he : M p = ((M a)⁻¹ * M q * M a)⁻¹ := by rw [ha,map_mul,map_mul,map_inv,map_inv]; group
    refine ⟨(M a)⁻¹*d*a,?_⟩
    rw [he,hd]
    cases flip <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> rw [ha] <;> group

universe u v w
variable {P₀ : WP.PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource B) {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b : Fin r → PSLAxis S.reference.val) (hs : IsSimpleCut S.reference.val b)

local notation "Δ" => l.group
local notation "κ" => prescribedNativeTuple S.reference.val l b
local notation "hTuple" => prescribedNativeTuple_simple_disjoint S.reference.val l b hs
local notation "hI" => (hTuple).1
local notation "hS" => (hTuple).2.1
local notation "hD" => (hTuple).2.2
local notation "hf" => actual_reference_native_finite_area S.reference l
local notation "β" => peripheralCuspClassEquiv S.reference.val l S.referencePeripheral
local notation "D" => cutData Δ κ hI hS hD hf β
local notation "M₀" => S.markingGroup
local notation "P" => S.referencePeripheral

include W₀ in
/-- Each physical flip of the actual reference descriptor is realized by
an original orientation preserving marking fixing the true oriented
peripheral labels of the given reference source. -/
theorem reference_ordered_flip_of_native_descriptor_automorphism
    (ε : Fin r → Bool) (hFlip : (D).FlipPreserves ε) : ReferenceOrderedCutFlip M₀ b ε := by
  obtain ⟨v,hGen,hCusp,hEdge⟩ := hFlip
  let a : WP.External.MulticurveCutData.Isomorphism D D := ⟨v,ε,hGen,hCusp,hEdge⟩
  have st := native_marked_vertex_stable Δ κ hI hS hD hf β
  obtain ⟨H,G,M,hIso,hProj,hAct,hAxes,_,hCusp⟩ :=
    exists_marked_original_regluing_with_positive_cusps Δ Δ κ hI hS hD hf β κ hI hS hD hf β a W₀ st
  let E := l.equivalence
  let f : MulAut (Deck S.reference.val) := E.symm.trans (M.trans E)
  have hCuspPreserve (j : Fin n) : ∃ d : Δ, M (E.symm ((P).generator j)) = d*E.symm ((P).generator j)*d⁻¹ := by
    let p := peripheralPrimitive S.reference.val l P j
    let q := cuspClassPrimitive Δ (β j)
    let qPlus := positiveCuspPrimitive Δ (β j)
    have hRel : Quotient.mk (parabolicCuspSetoid Δ) p = Quotient.mk (parabolicCuspSetoid Δ) q :=
      (Quotient.out_eq (β j)).symm
    have hRep : ∃ d : Δ, qPlus = d*q.val*d⁻¹ ∨ qPlus = d*q.val⁻¹*d⁻¹ := by
      refine ⟨1,?_⟩
      by_cases hp : 0 < cuspClassShift Δ (β j)
      · exact Or.inl (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
      · exact Or.inr (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
    have hPos : ∃ d : Δ, M qPlus = d*(if false then qPlus⁻¹ else qPlus)*d⁻¹ := hCusp j
    have hQ := conjugacy_reversal_independent_of_representative M q.val qPlus false hRep hPos
    have hP := conjugacy_reversal_independent_of_representative M p.val q.val false
      ((parabolicCuspClass_eq_iff Δ p q).mp hRel) hQ
    exact hP
  have hGeo : GeometricMarkingChange P f := by
    refine ⟨fun j => ?_,G,hIso,fun d z => ?_⟩
    · obtain ⟨δ,hδ⟩ := hCuspPreserve j
      refine ⟨E δ,?_⟩
      change E (M (E.symm ((P).generator j))) = _
      rw [hδ,map_mul,map_mul,map_inv,E.apply_symm_apply]
    · let d₀ := E.symm d
      have hA := lift_action S.reference.val l d₀ z
      have hB := lift_action S.reference.val l (M d₀) (G z)
      change G ((d : PSL2) • z) = (E (M d₀) : PSL2) • G z
      rw [hB]
      change G ((d : PSL2) • z) = M d₀ • G z
      rw [← hAct d₀]
      apply congrArg G
      rw [show d = l.equivalence d₀ from (E.apply_symm_apply d).symm]
      exact hA
  let q : (M₀).geometricAut := ⟨f,((M₀).geometric_mem f).mpr hGeo⟩
  have hWords (i : Fin r) : ∃ d : Deck S.reference.val,
      f (b i).deck = d * (if ε i then (b i).deck⁻¹ else (b i).deck) * d⁻¹ := by
    let p := nativePrimitiveAxis S.reference.val l (b i)
    let u := Classes.representative Δ (κ i)
    have hClass : Classes.classOf Δ p = Classes.classOf Δ u := (Classes.class_representative Δ (κ i)).symm
    have hRel := (Classes.class_eq_iff Δ p u).mp hClass
    have hChoice : ∃ d : Δ, (deckEquiv Δ).symm u.deck = d*((deckEquiv Δ).symm p.deck)*d⁻¹ ∨
        (deckEquiv Δ).symm u.deck = d*((deckEquiv Δ).symm p.deck)⁻¹*d⁻¹ := by
      obtain ⟨d,h | h⟩ := hRel
      · exact ⟨(deckEquiv Δ).symm d,Or.inl (by simpa only [map_mul,map_inv] using congrArg (deckEquiv Δ).symm h)⟩
      · exact ⟨(deckEquiv Δ).symm d,Or.inr (by simpa only [map_mul,map_inv] using congrArg (deckEquiv Δ).symm h)⟩
    have hActAxis := original_oriented_seam_deck_readout Δ Δ (κ i) (κ i) (ε i) G M hAct
      (fun t => (hProj (u.axis t)).trans (hAxes i t))
    obtain ⟨d,hd⟩ := conjugacy_reversal_independent_of_representative M
      ((deckEquiv Δ).symm p.deck) ((deckEquiv Δ).symm u.deck) (ε i) hChoice hActAxis
    have hRaw : (deckEquiv Δ).symm p.deck = E.symm (b i).deck := (deckEquiv Δ).symm_apply_apply _
    refine ⟨E d,?_⟩
    change E (M (E.symm (b i).deck)) = _
    rw [hRaw] at hd
    have hDpsl := congrArg E hd
    cases he : ε i <;> simpa only [he,Bool.false_eq_true,ite_false,ite_true,map_mul,map_inv,
      MulEquiv.apply_symm_apply] using hDpsl
  have hFix : mappingClassOf P M₀ q ∈ referenceOrderedTupleStabilizer M₀ (fun i => (b i).deck) := by
    apply (markingClassOf_mem_referenceOrderedTupleStabilizer M₀ (fun i => (b i).deck) q).mpr
    intro i
    obtain ⟨d,hd⟩ := hWords i
    cases he : ε i
    · exact ⟨d,Or.inl (by simpa only [he,Bool.false_eq_true,ite_false] using hd)⟩
    · exact ⟨d,Or.inr (by simpa only [he,ite_true] using hd)⟩
  refine ⟨⟨mappingClassOf P M₀ q,hFix⟩,fun i => ?_⟩
  change mappingClassOf P M₀ q • ConjClasses.mk (b i).deck = _
  rw [markingClassOf_conjClass]
  obtain ⟨d,hd⟩ := hWords i
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_iff.mpr ⟨d,hd.symm⟩).symm)

end WP.V5.GenuineChildCut
