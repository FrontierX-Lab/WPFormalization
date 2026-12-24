import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPrescribedChamberMarking
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalClosedChamberArbitraryAction
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveOriginalCuspGenerator
import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations

/-! The relative realization is independent of the original geometric
marking chosen for the child chart, with exact transport of its deck
automorphism through that very marking. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.CoreMarking WP.V5.Local.CoreEnds
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Topology WP.Topology.StandardOrientable
open WP.V5.Spectral.ActualCuspCountProof

variable (R : CofiniteSurfaceGroup) (r : SL2Lift (Deck R.val))
  [DiscreteTopology r.group] [IsCancelSMul r.group ℍ]
  (hr : OrbitSurface.area r.group univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
  (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  (hD : pieceGroup Δ F z = l.group)
  (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
  {a k : ℕ} (P : PeripheralSystem R.val (a+k))
  (Q : PeripheralSystem Γ a) (B : BoundarySystem Γ k)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "U" => cutComponent Δ F z
local notation "I" => imageDomain D C
local notation "K₀" => deepParabolicTruncation r.group d
local notation "M₀" => coreBoundary r.group d
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd₀ z hz hf
local notation "Eₗ" => actualTargetEndLabels Δ F z Γ l hD hC Q B
local notation "Eₛ" => peripheralCuspClassEquiv R.val r P
local notation "q" j:max => markedEndDeck Δ F hs hd₀ z hz j

private theorem preserves_conjugacy_of_signed {G : Type*} [Group G] (A : MulAut G) {s t : G}
    (h : ∃ e : G, t = e*s*e⁻¹ ∨ t = e*s⁻¹*e⁻¹)
    (hA : ∃ b : G, A s = b*s*b⁻¹) :
    ∃ b : G, A t = b*t*b⁻¹ := by
  obtain ⟨b,hb⟩ := hA
  obtain ⟨e,he | he⟩ := h <;> refine ⟨A e*b*e⁻¹,?_⟩
  · rw [he,map_mul,map_mul,map_inv,hb]
    group
  · rw [he,map_mul,map_mul,map_inv,map_inv,hb]
    group

include hr hd hdF hC in
/-- For the exact original labelled comparison used by the child chart,
every geometric class has a representative on the actual original
closed piece fixing its physical boundary pointwise. The full based
action is the literal transported automorphism of that comparison. -/
theorem exists_original_relative_realization_from_child_marking {g : ℕ}
    (P₀ : PairModel K₀ M₀ g (a+k)) (Q₀ : PairModel K M g (a+k))
    (hValid : 1 ≤ g ∨ 1 ≤ a+k) (J : CoreMarking R Γ P Q B)
    (u : MulAut (Deck R.val)) (hu : GeometricMarkingChange P u) :
    let m := coherentLiftOnEqualSubgroup l D hD
    let e : D ≃* Deck Γ := m.equivalence
    let j := J.equivalence.trans e.symm
    let A := j.symm.trans (u.trans j)
    (∃ (f : Space D C ≃ₜ Space D C) (L : ℍ ≃ₜ ℍ),
      IsotopicToIdentity L ∧ MapsTo L U U ∧
      (∀ x : Space D C, x.val ∈ frontier I → f x = x) ∧
      (∀ (x : C) (hx : L x.val ∈ C), f (restrictedProjection D C x) =
        restrictedProjection D C ⟨L x.val,hx⟩) ∧
      ∀ (b : D) x, L (b • x) = A b • L x) ∧
    ∀ c : ParabolicCuspClass D, ∃ b : D, A (positiveCuspPrimitive D c) =
      b * positiveCuspPrimitive D c * b⁻¹ := by
  let m := coherentLiftOnEqualSubgroup l D hD
  let e : D ≃* Deck Γ := m.equivalence
  let j := J.equivalence.trans e.symm
  let A : MulAut D := j.symm.trans (u.trans j)
  change (∃ (f : Space D C ≃ₜ Space D C) (L : ℍ ≃ₜ ℍ),
      IsotopicToIdentity L ∧ MapsTo L U U ∧
      (∀ x : Space D C, x.val ∈ frontier I → f x = x) ∧
      (∀ (x : C) (hx : L x.val ∈ C), f (restrictedProjection D C x) =
        restrictedProjection D C ⟨L x.val,hx⟩) ∧
      ∀ (b : D) x, L (b • x) = A b • L x) ∧ _
  obtain ⟨J₀,H₀,E₀,_,hEnds,hProj₀,hDeck₀⟩ :=
    exists_original_prescribed_completed_chamber_marking R r hr d hd hdF Δ F hs hd₀ z hz hf Γ l hD hC
      P Q B P₀ Q₀ hValid
  obtain ⟨huLabel,V,hV,hDeckV⟩ := hu
  let G := J.plane.symm.trans (V.trans J.plane)
  have hG : IsotopicToIdentity G :=
    plane_isotopicToIdentity_composition (plane_isotopicToIdentity_symm J.oriented)
      (plane_isotopicToIdentity_composition hV J.oriented)
  have hLift (b : Deck R.val) (x : ℍ) :
      (J.equivalence b : PSL2) • x = (j b : D) • x := by
    have he := lift_action Γ m (j b) x
    change (e (e.symm (J.equivalence b)) : PSL2) • x = (j b : D) • x at he
    rwa [e.apply_symm_apply] at he
  have hBack (b : D) (x : ℍ) : J.plane.symm (b • x) =
      (j.symm b : PSL2) • J.plane.symm x := by
    apply J.plane.injective
    rw [J.plane.apply_symm_apply,J.equivariant,J.plane.apply_symm_apply,hLift,j.apply_symm_apply]
  have hA (b : D) (x : ℍ) : G (b • x) = A b • G x := by
    change J.plane (V (J.plane.symm (b • x))) =
      j (u (j.symm b)) • J.plane (V (J.plane.symm x))
    rw [hBack,hDeckV,J.equivariant,hLift]
  have hJ (i : Fin (a+k)) : pslConjugateOrInverse
      (J.equivalence (P.generator i)) (e (q (Eₗ i))) := by
    have hGen := actualMarkedCoreEnd_generator Δ F hs hd₀ z hz Γ l hD hC (Eₗ i)
    change (actualMarkedCoreEnd Δ F hs hd₀ z hz Γ l hD hC (Eₗ i)).generator = e (q (Eₗ i)) at hGen
    rw [← hGen]
    have hLabels := actualTargetEndLabels_generators Δ F hs hd₀ z hz Γ l hD hC Q B
    induction i using Fin.addCases with
    | left i =>
      exact pslConjugateOrInverse_equivalence.trans (J.cusp_labels i)
        (pslConjugateOrInverse_equivalence.symm (hLabels.1 i))
    | right i =>
      exact pslConjugateOrInverse_equivalence.trans (J.boundary_labels i)
        (pslConjugateOrInverse_equivalence.symm (hLabels.2 i))
  have hPositive (w : markedIndex Δ F z) : ∃ b : D, A (q w) = b * q w * b⁻¹ := by
    let i := (Eₗ).symm w
    have hi : Eₗ i = w := (Eₗ).apply_symm_apply w
    have h := hJ i
    rw [hi] at h
    obtain ⟨b,hb | hb⟩ := h
    all_goals
      have hs : ∃ v : D, A (j (P.generator i)) = v * j (P.generator i) * v⁻¹ := by
        obtain ⟨v,hv⟩ := huLabel i
        refine ⟨j v,?_⟩
        change j (u (j.symm (j (P.generator i)))) = _
        rw [j.symm_apply_apply,hv,map_mul,map_mul,map_inv]
    · exact preserves_conjugacy_of_signed A ⟨e.symm b,
        Or.inl (by simpa only [j,MulEquiv.trans_apply,map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm hb)⟩ hs
    · exact preserves_conjugacy_of_signed A ⟨e.symm b,
        Or.inr (by simpa only [j,MulEquiv.trans_apply,map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm hb)⟩ hs
  constructor
  · obtain ⟨f,L,hL,hU,_,hFix,hProj,hE⟩ := exists_original_closed_chamber_with_prescribed_deck_action
      r.group hr d hd hdF Δ F hs hd₀ z hz ((Eₛ).symm.trans Eₗ) H₀ J₀.plane E₀ hEnds
      J₀.oriented hProj₀ hDeck₀ G hG A hA (fun w => let ⟨b,hb⟩ := hPositive w; ⟨b,Or.inl hb⟩)
    exact ⟨f,L,hL,hU,hFix,hProj,hE⟩
  · intro c
    obtain ⟨b,hb⟩ := hPositive (.inr c)
    change A (cuspClassPrimitive D c).val = b * (cuspClassPrimitive D c).val * b⁻¹ at hb
    refine ⟨b,?_⟩
    change A (positiveCuspPrimitive D c) = b * positiveCuspPrimitive D c * b⁻¹
    unfold positiveCuspPrimitive positiveParabolicGenerator
    split_ifs
    · exact hb
    · rw [map_inv,hb,mul_inv_rev,mul_inv_rev,inv_inv]
      group

end WP.V5.Local.MarkedReference
