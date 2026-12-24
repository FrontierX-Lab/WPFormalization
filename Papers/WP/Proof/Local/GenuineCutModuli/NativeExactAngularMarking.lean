import Papers.WP.Proof.Local.GenuineCutModuli.OriginalExactAngularChamberMarking
import Papers.WP.Proof.Local.GenuineCutModuli.NativeAngularSignedEndWords

/-! Upgrade the actual native angular comparison to the exact originally
prescribed based words without changing its physical angular circles. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport
open WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.BoundaryRelabelProposal
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ))
  (hs₁ : ∀ c ∈ F', InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd₁ : ∀ c ∈ F', ∀ d ∈ F', c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z' : ℍ) (hz' : z' ∈ cutOpen Λ F') (hf' : OrbitSurface.area Λ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd₀ z hz hf
local notation "J" => markedIndex Δ F z
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd₀ z hz
local notation "U" => range (Sum.inr : ParabolicCuspClass D → J)
local notation "ρ" => OrbitSurface.projection D
local notation "D'" => pieceGroup Λ F' z'
local notation "C'" => pieceDomain Λ F' z'
local notation "K'" => finiteCutCompactCore Λ F' z' hz'
local notation "M'" => markedCoreBoundary Λ F' hs₁ hd₁ z' hz' hf'
local notation "J'" => markedIndex Λ F' z'
local notation "T'" => actualTargetClosedCylinderEnds Λ F' hs₁ hd₁ z' hz'
local notation "U'" => range (Sum.inr : ParabolicCuspClass D' → J')
local notation "ρ'" => OrbitSurface.projection D'
local notation "X" => Space D C
local notation "X'" => Space D' C'
local notation "B" => ConnectedComponents (boundary D C)
local notation "B'" => ConnectedComponents (boundary D' C')
local notation "ell" => physicalPeriod Δ F hs hd₀ z hz
local notation "ell'" => physicalPeriod Λ F' hs₁ hd₁ z' hz'
local notation "χ" => (fun k : B => fun t : AddCircle (ell k) =>
  (physicalCircle Δ F hs hd₀ z hz k t).val.val)
local notation "χ'" => (fun k : B' => fun t : AddCircle (ell' k) =>
  (physicalCircle Λ F' hs₁ hd₁ z' hz' k t).val.val)

local notation "p" => restrictedProjection D C
local notation "p'" => restrictedProjection D' C'
local notation "g" j:max => markedEndDeck Δ F hs hd₀ z hz j
local notation "g'" j:max => markedEndDeck Λ F' hs₁ hd₁ z' hz' j
local notation "S" => actualClosedCuspCylinders Γ d hd (hdF.trans_le fillCut_small)
local notation "π" => OrbitSurface.projection Γ

include hΓ in
omit hf hf' in
/-- When the actual prescribed marking transports each signed primitive
end correctly, the native angular model can be realized by that same
based deck map. -/
theorem exists_native_exact_angular_marking
    (γ : ParabolicCuspClass Γ ≃ J')
    (H₀ : OrbitSurface Γ ≃ₜ OrbitSurface D') (G₀ : ℍ ≃ₜ ℍ) (E₀ : Γ ≃* D')
    (hEnds : ∀ c, H₀ '' (S).ends c = (T').ends (γ c))
    (hG₀ : IsotopicToIdentity G₀)
    (hProj₀ : ∀ y, ρ' (G₀ y) = H₀ (π y))
    (hDeck₀ : ∀ (a : Γ) y, G₀ (a • y) = E₀ a • G₀ y)
    (β : J ≃ J') (β₀ : B ≃ B') (hβ : ∀ k, β (.inl k) = .inl (β₀ k))
    (ψ : ParabolicCuspClass D ≃ ParabolicCuspClass D')
    (hψ : ∀ i, β (.inr i) = .inr (ψ i))
    (hNative : NativeOrientedAngularChamberRadiusData Δ F hs hd₀ z hz Λ F' hs₁ hd₁ z' hz' β β₀)
    (L : ℍ ≃ₜ ℍ) (μ : D ≃* D') (hL : IsotopicToIdentity L)
    (hMark : ∀ (a : D) y, L (a • y) = μ a • L y)
    (hLabel : ∀ j : J, ∃ a : D',
      μ (g j) = a * (g' (β j)) * a⁻¹ ∨ μ (g j) = a * (g' (β j))⁻¹ * a⁻¹) :
    ∃ (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (s : B → ℤ),
      IsotopicToIdentity G ∧ G '' C = C' ∧
      (∀ y : C, ρ' (G y.val) = (f (p y)).val) ∧
      (∀ (a : D) y, G (a • y) = μ a • G y) ∧
      (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
        χ' (β₀ k) (AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t)) := by
  obtain ⟨f,G,E,s,a,x,hIso,hx,hGerm,hMap,hProj,hDeck,hR,hSign,hAngle⟩ := hNative
  have hOrig := native_angular_comparison_transports_signed_end_words Δ F hs hd₀ z hz
    Λ F' hs₁ hd₁ z' hz' β β₀ hβ ψ hψ f G E s hIso hProj hDeck hR hSign hAngle
  have hRel (j : J') : ∃ a : D',
      μ (E.symm (g' j)) = a * (g' j) * a⁻¹ ∨ μ (E.symm (g' j)) = a * (g' j)⁻¹ * a⁻¹ := by
    obtain ⟨i,rfl⟩ := β.surjective j
    exact signed_primitive_class_transported_of_common_word E μ (g i) (g' (β i)) (g' (β i))
      (hOrig i) (hLabel i)
  obtain ⟨f',G',hG',hClosed,hFix,hProj',hDeck'⟩ :=
    exists_original_exact_closed_chamber_comparison Γ hΓ d hd hdF Δ F z Λ F' hs₁ hd₁ z' hz'
      γ H₀ G₀ E₀ hEnds hG₀ hProj₀ hDeck₀ f G E hIso hProj hDeck L μ hL hMark hRel
  refine ⟨f',G',s,hG',hClosed,hProj',hDeck',hSign,fun k t => ?_⟩
  rw [hFix _ ?_,hAngle]
  rw [hAngle]
  exact (physicalCircle Λ F' hs₁ hd₁ z' hz' (β₀ k) _).val.property

local notation "K₀" => deepParabolicTruncation Γ d
local notation "M₀" => coreBoundary Γ d

include hΓ hd hdF in
/-- A common exact compact reference pair supplies a native angular
comparison for the two actual chosen original chambers. -/
theorem exists_native_exact_angular_marking_from_standard_pairs
    {genus ends : ℕ} (P : PairModel K₀ M₀ genus ends)
    (Q : PairModel K M genus ends) (Q' : PairModel K' M' genus ends)
    (hValid : 1 ≤ genus ∨ 1 ≤ ends)
    (β₀ : B ≃ B') (ψ : ParabolicCuspClass D ≃ ParabolicCuspClass D')
    (L : ℍ ≃ₜ ℍ) (μ : D ≃* D') (hL : IsotopicToIdentity L)
    (hMark : ∀ (a : D) y, L (a • y) = μ a • L y)
    (hLabel : ∀ j : J, ∃ a : D',
      μ (g j) = a * (g' ((Equiv.sumCongr β₀ ψ) j)) * a⁻¹ ∨
        μ (g j) = a * (g' ((Equiv.sumCongr β₀ ψ) j))⁻¹ * a⁻¹) :
    ∃ (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (s : B → ℤ),
      IsotopicToIdentity G ∧ G '' C = C' ∧
      (∀ y : C, ρ' (G y.val) = (f (p y)).val) ∧
      (∀ (a : D) y, G (a • y) = μ a • G y) ∧
      (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
        χ' (β₀ k) (AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t)) := by
  let β : J ≃ J' := Equiv.sumCongr β₀ ψ
  have hCusp : β '' U = U' := by
    rw [← range_comp]
    change range (Sum.inr ∘ ψ) = _
    rw [range_comp,ψ.surjective.range_eq,image_univ]
  have hNative := exists_native_oriented_angular_data_preserves_deep_radius Γ hΓ d hd hdF
    Δ F hs hd₀ z hz hf Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β hCusp β₀ (fun _ => rfl)
  obtain ⟨γ,_,_⟩ := actual_compact_pair_comparison_neck_labels Λ F' hs₁ hd₁ z' hz' hf' Γ hΓ d hd
    (hdF.trans_le fillCut_small) P Q'
  obtain ⟨H₀,G₀,E₀,_,_,_,hEnds,hG₀,_,_,_,hProj₀,hDeck₀⟩ :=
    exists_native_completed_oriented_reference_comparison Γ hΓ d hd hdF
      Λ F' hs₁ hd₁ z' hz' hf' P Q' hValid γ
  exact exists_native_exact_angular_marking Γ hΓ d hd hdF Δ F hs hd₀ z hz Λ F' hs₁ hd₁ z' hz'
    γ H₀ G₀ E₀ hEnds hG₀ hProj₀ hDeck₀ β β₀ (fun _ => rfl) ψ (fun _ => rfl)
    hNative L μ hL hMark hLabel

include hΓ hd hdF in
/-- The two original marked plane models give the exact moving closed
angular comparison for their common original labelled words. -/
theorem exists_native_exact_angular_marking_of_shared_reference
    {genus ends : ℕ} (P : PairModel K₀ M₀ genus ends)
    (Q : PairModel K M genus ends) (Q' : PairModel K' M' genus ends)
    (hValid : 1 ≤ genus ∨ 1 ≤ ends)
    (β₀ : B ≃ B') (ψ : ParabolicCuspClass D ≃ ParabolicCuspClass D')
    (R : CofiniteSurfaceGroup) (slots : J → Deck R.val)
    (e : Deck R.val ≃* D) (e' : Deck R.val ≃* D')
    (H : ℍ ≃ₜ ℍ) (H' : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H) (hH' : IsotopicToIdentity H')
    (hE : ∀ (a : Deck R.val) y, H ((a : PSL2) • y) = e a • H y)
    (hE' : ∀ (a : Deck R.val) y, H' ((a : PSL2) • y) = e' a • H' y)
    (hWords : ∀ j : J, ∃ a : D,
      e (slots j) = a * (g j) * a⁻¹ ∨ e (slots j) = a * (g j)⁻¹ * a⁻¹)
    (hWords' : ∀ j : J, ∃ a : D',
      e' (slots j) = a * (g' ((Equiv.sumCongr β₀ ψ) j)) * a⁻¹ ∨
        e' (slots j) = a * (g' ((Equiv.sumCongr β₀ ψ) j))⁻¹ * a⁻¹) :
    let μ := e.symm.trans e'
    ∃ (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ) (s : B → ℤ),
      IsotopicToIdentity G ∧ G '' C = C' ∧
      (∀ y : C, ρ' (G y.val) = (f (p y)).val) ∧
      (∀ (a : D) y, G (a • y) = μ a • G y) ∧
      (∀ k, s k = 1 ∨ s k = -1) ∧
      ∀ (k : B) (t : AddCircle (ell k)), f (χ k t) =
        χ' (β₀ k) (AddCircle.homeomorphAddCircle (ell k) (ell' (β₀ k))
          (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
          (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' (β₀ k)).ne' (s k • t)) := by
  intro μ
  let L := H.symm.trans H'
  have hL : IsotopicToIdentity L :=
    plane_isotopicToIdentity_composition (plane_isotopicToIdentity_symm hH) hH'
  have hInv (a : D) (y : ℍ) : H.symm (a • y) = (e.symm a : PSL2) • H.symm y := by
    apply H.injective
    rw [H.apply_symm_apply,hE,H.apply_symm_apply,e.apply_symm_apply]
  have hDeck (a : D) (y : ℍ) : L (a • y) = μ a • L y := by
    change H' (H.symm (a • y)) = e' (e.symm a) • H' (H.symm y)
    rw [hInv,hE']
  refine exists_native_exact_angular_marking_from_standard_pairs Γ hΓ d hd hdF
    Δ F hs hd₀ z hz hf Λ F' hs₁ hd₁ z' hz' hf' P Q Q' hValid β₀ ψ L μ hL hDeck (fun j => ?_)
  exact signed_primitive_class_transported_of_common_word e e' (slots j) (g j)
    (g' ((Equiv.sumCongr β₀ ψ) j)) (hWords j) (hWords' j)

/-- An exact comparison of the physical circles gives the corresponding
projected law on both full real arclength axes. -/
theorem native_exact_angular_projection_real
    (f : X ≃ₜ X') (G : ℍ ≃ₜ ℍ)
    (hProj : ∀ y : C, ρ' (G y.val) = (f (p y)).val)
    (k : B) (l : B') (s : ℤ)
    (hAngle : ∀ t : AddCircle (ell k), f (χ k t) =
      χ' l (AddCircle.homeomorphAddCircle (ell k) (ell' l)
        (physicalPeriod_pos Δ F hs hd₀ z hz k).ne'
        (physicalPeriod_pos Λ F' hs₁ hd₁ z' hz' l).ne' (s • t)))
    (t : ℝ) :
    ρ' (G (retainedPantsPhysicalAxis Δ F z hz hs hd₀ k t).val) =
      ρ' (retainedPantsPhysicalAxis Λ F' z' hz' hs₁ hd₁ l
        (((s : ℝ) * (ell' l / ell k)) * t + 0)).val := by
  rw [hProj,retainedPantsPhysicalAxis_project,hAngle]
  rw [show (s • (t : AddCircle (ell k))) =
    (((s : ℝ) * t : ℝ) : AddCircle (ell k)) by rw [← AddCircle.coe_zsmul,zsmul_eq_mul]]
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  have hp : ((s : ℝ) * t) * ((ell k)⁻¹ * ell' l) = (s : ℝ) * (ell' l / ell k) * t + 0 := by
    rw [div_eq_mul_inv]
    ring
  rw [hp]
  exact congrArg Subtype.val (retainedPantsPhysicalAxis_project Λ F' z' hz' hs₁ hd₁ l _).symm

end WP.V5.Local.MarkedReference
