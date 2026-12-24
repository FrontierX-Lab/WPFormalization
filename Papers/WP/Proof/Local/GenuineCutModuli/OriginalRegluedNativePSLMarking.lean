import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeFamilyRegluing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedBasedCutTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberStabilizerUniqueness
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer

/-! The glued native deck automorphism is a positive geometric marking
of the original PSL reference. Its chamber return is the same one
computed by restriction on the original cut tree. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut ConvexDomain
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Joint (lift_action)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "hz" c:max => lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "Ω" c:max => pieceGroup l.group F (z c)

private theorem nativeCutOpen_eq :
    FiniteCut.cutOpen l.group F = CutTree.cutOpen Γ a := by
  have h := prescribedNativeTuple_cutOpen Γ l a
  rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ] at h
  exact h

/-- The actual native representative point specifies its literal PSL
lifted chamber. -/
def originalNativeRegluingChamber (c : Fin (D).components) : Vertex Γ a :=
  ConnectedComponents.mk ⟨z c,nativeCutOpen_eq R l κ ▸ hz c⟩

local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "H" c:max => componentStabilizer Γ a (V c)

/-- The genuine native piece stabilizer, as a subgroup of the original
marked PSL cut tree. -/
def originalNativeRegluingStabilizer (c : Fin (D).components) : Ω c ≃* H c := by
  let F' := orderedCut l.group (prescribedNativeTuple Γ l a)
  have hF : F = F' := by dsimp [F']; rw [prescribedNativeTuple_nativeReferencePSLAxis Γ l κ]
  have hΩ := congrArg (fun S => pieceGroup l.group S (z c)) hF
  let E := originalNativePieceStabilizerEquiv Γ l a (V c) (z c)
    (show z c ∈ componentRegion Γ a (V c) from ⟨nativeCutOpen_eq R l κ ▸ hz c,rfl⟩)
  exact (MulEquiv.subgroupCongr hΩ).trans E

local notation "I" c:max => originalNativeRegluingStabilizer R l P κ hi hs hd hf c

/-- The chart preserves the literal subgroup inclusion into the
coherent original deck group. -/
theorem originalNativeRegluingStabilizer_coe (c : Fin (D).components) (b : Ω c) :
    ((I c) b).val = l.equivalence (Subgroup.inclusion (pieceGroup_le l.group F (z c)) b) := rfl

private theorem original_native_positive_cusp_signed_word (i : Fin n) :
    pslConjugateOrInverse (P.generator i)
      (l.equivalence (positiveCuspPrimitive l.group (β i))) := by
  let G := cuspClassPrimitive l.group (β i)
  let F₀ := peripheralPrimitive Γ l P i
  have hClass : (Quotient.mk (parabolicCuspSetoid l.group) F₀ : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) G := (Quotient.out_eq (β i)).symm
  have hSigned : pslConjugateOrInverse (P.generator i) (l.equivalence G.val) := by
    obtain ⟨d,h | h⟩ := (parabolicCuspClass_eq_iff l.group F₀ G).mp hClass
    · refine ⟨l.equivalence d,Or.inl ?_⟩
      have h' := congrArg l.equivalence h
      change l.equivalence G.val = l.equivalence (d * peripheralLift Γ l P i * d⁻¹) at h'
      simpa only [map_mul,map_inv,peripheralLift_project] using h'
    · refine ⟨l.equivalence d,Or.inr ?_⟩
      have h' := congrArg l.equivalence h
      change l.equivalence G.val = l.equivalence (d * (peripheralLift Γ l P i)⁻¹ * d⁻¹) at h'
      simpa only [map_mul,map_inv,peripheralLift_project] using h'
  apply pslConjugateOrInverse_equivalence.trans hSigned
  unfold positiveCuspPrimitive positiveParabolicGenerator
  split_ifs
  · exact pslConjugateOrInverse_equivalence.refl _
  · refine ⟨1,Or.inr ?_⟩
    simp only [map_inv,one_mul,inv_one,mul_one]
    rfl

private theorem conjugacy_fixed_by_signed_conjugacy (f : MulAut (Deck Γ)) {s t : Deck Γ}
    (h : pslConjugateOrInverse s t) (hf : ∃ b : Deck Γ, f s = b*s*b⁻¹) :
    ∃ b : Deck Γ, f t = b*t*b⁻¹ := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨e,he | he⟩ := h <;> refine ⟨f e*b*e⁻¹,?_⟩
  · rw [he,map_mul,map_mul,map_inv,hb]
    group
  · rw [he,map_mul,map_mul,map_inv,map_inv,hb]
    group

/-- The native regluing action transports to the original PSL reference
and its based tree restriction realizes the actual local automorphisms. -/
theorem exists_original_native_reglued_marking_restriction
    (i₀ : Fin r)
    (E : MulAut l.group) (A : ℍ ≃ₜ ℍ) (hA : IsotopicToIdentity A)
    (hDeck : ∀ (d : l.group) x, A (d • x) = E d • A x)
    (hCuff : ∀ i, ∃ d : l.group,
      E ((deckEquiv l.group).symm (Classes.representative l.group (κ i)).deck) =
        d * (deckEquiv l.group).symm (Classes.representative l.group (κ i)).deck * d⁻¹)
    (hCusp : ∀ i, ∃ d : l.group, E (positiveCuspPrimitive l.group (β i)) =
      d * positiveCuspPrimitive l.group (β i) * d⁻¹)
    (M : ∀ c : Fin (D).components, MulAut (Ω c))
    (hLocal : ∀ c, ∃ d : l.group, ∀ b : Ω c,
      E (Subgroup.inclusion (pieceGroup_le l.group F (z c)) b) =
        d * (Subgroup.inclusion (pieceGroup_le l.group F (z c)) (M c b)) * d⁻¹)
    (hNoncyc : ∀ c, ¬IsCyclic (H c)) :
    let f : MulAut (Deck Γ) := l.equivalence.symm.trans (E.trans l.equivalence)
    GeometricMarkingChange P f ∧
      ∃ T : OriginalOrientedBasedCutTransport R a f, ∀ c,
        ∃ (d : Deck Γ) (hd : T.chambers (V c) = d • V c),
          originalRelativeChamberMarking Γ a f T.chambers T.equivariant (V c) d hd =
            (I c).symm.trans ((M c).trans (I c)) := by
  intro f
  let hS := nativeReferencePSLAxes_simple Γ l κ hs hd
  have hC (i : Fin n) : ∃ b : Deck Γ, f (P.generator i) = b * P.generator i * b⁻¹ := by
    let p := positiveCuspPrimitive l.group (β i)
    obtain ⟨d,hd⟩ := hCusp i
    refine conjugacy_fixed_by_signed_conjugacy R f
      (pslConjugateOrInverse_equivalence.symm (original_native_positive_cusp_signed_word R l P i))
      ⟨l.equivalence d,?_⟩
    change l.equivalence (E (l.equivalence.symm (l.equivalence p))) =
      l.equivalence d * l.equivalence p * (l.equivalence d)⁻¹
    rw [l.equivalence.symm_apply_apply,show E p = d*p*d⁻¹ from hd,map_mul,map_mul,map_inv]
  have hG : GeometricMarkingChange P f := by
    refine ⟨hC,A,hA,fun d x => ?_⟩
    let b := l.equivalence.symm d
    change A ((d : PSL2) • x) = (l.equivalence (E b) : PSL2) • A x
    rw [← show l.equivalence b = d from l.equivalence.apply_symm_apply d,
      lift_action Γ l b, lift_action Γ l (E b)]
    exact hDeck b x
  have hWord (i : Fin r) : ∃ d : Deck Γ, f (a i).deck = d * (a i).deck * d⁻¹ := by
    let p := (deckEquiv l.group).symm (Classes.representative l.group (κ i)).deck
    obtain ⟨d,hd⟩ := hCuff i
    refine ⟨l.equivalence d,?_⟩
    change l.equivalence (E (l.equivalence.symm (l.equivalence p))) =
      l.equivalence d * l.equivalence p * (l.equivalence d)⁻¹
    rw [l.equivalence.symm_apply_apply,show E p = d*p*d⁻¹ from hd,map_mul,map_mul,map_inv]
  obtain ⟨T⟩ := OriginalOrientedBasedCutTransport.exists_of_geometric P hS i₀ R.property.2 f hG hWord
  refine ⟨hG,T,fun c => ?_⟩
  obtain ⟨d,hD⟩ := hLocal c
  let N : MulAut (H c) := (I c).symm.trans ((M c).trans (I c))
  have hN (b : H c) : f b.val = l.equivalence d * (N b).val * (l.equivalence d)⁻¹ := by
    obtain ⟨w,rfl⟩ := (I c).surjective b
    change f (((I c) w).val) = l.equivalence d * ((I c) (M c ((I c).symm ((I c) w)))).val * (l.equivalence d)⁻¹
    rw [(I c).symm_apply_apply,originalNativeRegluingStabilizer_coe,originalNativeRegluingStabilizer_coe]
    change l.equivalence (E (l.equivalence.symm (l.equivalence _))) = _
    rw [l.equivalence.symm_apply_apply,hD,map_mul,map_mul,map_inv]
  have hR := original_chamber_return_of_reglued_words Γ a hS (V c) (hNoncyc c) f
    T.chambers T.equivariant (l.equivalence d) N hN
  refine ⟨l.equivalence d,hR,?_⟩
  apply MulEquiv.ext
  intro b
  apply Subtype.ext
  change (l.equivalence d)⁻¹ * f b.val * l.equivalence d = (N b).val
  rw [hN]
  group

end WP.V5.Local.CutTree
