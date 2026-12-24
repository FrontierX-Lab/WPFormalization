import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedStandardPairs
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedCuspBinding
import Papers.WP.Proof.Local.BorderedSource.FiniteCutRootGenus

/-! The native closed core of the chosen original lift has the same
standard pair as the canonical lift of that exact downstairs chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels WP.Topology.StandardOrientable
open WP.V5.Stage1.ExteriorConsequences (connectedComponentsEquiv)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace Δ (κ e)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "A" => componentEquiv Δ κ hi hs hd hf β

/-- The comparison with the factory lift gives the original marked cusp
fibre for the actual placed lift of the same downstairs component. -/
def native_arbitrary_lift_cusp_fibre_equiv (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ParabolicCuspClass (pieceGroup Δ F z) ≃
      {i : Fin n // (D).cuspVertex i = (A) (factoryVertex Δ F z hz)} := by
  let v := factoryVertex Δ F z hz
  let c := (A) v
  let z₀ := GlobalFactory.lift Δ F ((A).symm c)
  have hImage : ambientComponentImage Δ F z = ambientComponentImage Δ F z₀ :=
    (factory_image_eq Δ F z hz).trans (congrArg (ambientComponentImage Δ F ∘ GlobalFactory.lift Δ F)
      ((A).symm_apply_apply v).symm)
  let b := sameImageTransporter Δ F F z z₀ hz hImage
  let hb := sameImageTransporter_spec Δ F F z z₀ hz hImage
  exact (componentCuspEquiv Δ F F z z₀ b hb).trans
    (nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c)

/-- The actual placed boundary components have the original marked
half-side fibre cardinality, independently of native lift choices. -/
def native_arbitrary_lift_half_side_fibre_equiv (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) ≃
      {i : Fin r × Fin 2 // (D).edgeVertex i = (A) (factoryVertex Δ F z hz)} := by
  let v := factoryVertex Δ F z hz
  let c := (A) v
  let z₀ := GlobalFactory.lift Δ F ((A).symm c)
  have hImage : ambientComponentImage Δ F z = ambientComponentImage Δ F z₀ :=
    (factory_image_eq Δ F z hz).trans (congrArg (ambientComponentImage Δ F ∘ GlobalFactory.lift Δ F)
      ((A).symm_apply_apply v).symm)
  let b := sameImageTransporter Δ F F z z₀ hz hImage
  let hb := sameImageTransporter_spec Δ F F z z₀ hz hImage
  let H := (closedPieceConjugacy Δ F F z z₀ b hb).toHomeomorph
  let Hb := H.subtype (closedPieceConjugacy_boundary Δ F F z z₀ b hb)
  exact (connectedComponentsEquiv Hb).trans (nativeMarkedPhysicalHalfSideEquiv Δ κ hi hs hd hf β c)


private theorem componentCuspEquiv_same_ambient_label
    (x y : ℍ) (hx : x ∈ cutOpen Δ F) (hy : y ∈ cutOpen Δ F)
    (a : Δ) (hA : (fun p : ℍ => a • p) '' cutComponent Δ F x = cutComponent Δ F y)
    (q : ParabolicCuspClass (pieceGroup Δ F x)) :
    finiteCutCuspClassMap Δ F y hy (componentCuspEquiv Δ F F x y a hA q) =
      finiteCutCuspClassMap Δ F x hx q := by
  refine Quotient.inductionOn q ?_
  intro q
  let E := componentGroupConjugacy Δ F F x y a hA
  have hPrim : E q.val ∈ primitiveParabolics (pieceGroup Δ F y) := by
    change E q.val ≠ 1 ∧ |Matrix.trace (E q.val : SL(2, ℝ)).val| = 2 ∧ _
    refine ⟨fun h => q.property.1 (E.injective (h.trans (map_one E).symm)),?_,?_⟩
    · change |Matrix.trace (((a : SL(2, ℝ)) * q.val * (a : SL(2, ℝ))⁻¹).val)| = 2
      rw [Axial.trace_conjugate]
      exact q.property.2.1
    · intro b k hk he
      apply q.property.2.2 (E.symm b) k hk
      apply E.injective
      rwa [map_pow,E.apply_symm_apply]
  let q' : primitiveParabolics (pieceGroup Δ F y) := ⟨E q.val,hPrim⟩
  change Quotient.mk (parabolicCuspSetoid Δ) (promotePieceParabolic Δ F y hy q') =
    Quotient.mk (parabolicCuspSetoid Δ) (promotePieceParabolic Δ F x hx q)
  symm
  apply (parabolicCuspClass_eq_iff Δ (promotePieceParabolic Δ F x hx q)
    (promotePieceParabolic Δ F y hy q')).mpr
  exact ⟨a,Or.inl (Subtype.ext rfl)⟩

/-- Promotion of the actual placed cusp agrees with its original ambient
label after transport to the factory lift. -/
theorem native_arbitrary_lift_cusp_fibre_label (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (q : ParabolicCuspClass (pieceGroup Δ F z)) :
    finiteCutCuspClassMap Δ F z hz q =
      β ((native_arbitrary_lift_cusp_fibre_equiv Δ κ hi hs hd hf β z hz) q).val := by
  let v := factoryVertex Δ F z hz
  let c := (A) v
  let z₀ := GlobalFactory.lift Δ F ((A).symm c)
  let h : ambientComponentImage Δ F z = ambientComponentImage Δ F z₀ :=
    (factory_image_eq Δ F z hz).trans (congrArg (ambientComponentImage Δ F ∘ GlobalFactory.lift Δ F)
      ((A).symm_apply_apply v).symm)
  let b := sameImageTransporter Δ F F z z₀ hz h
  let hb := sameImageTransporter_spec Δ F F z z₀ hz h
  let q₀ := componentCuspEquiv Δ F F z z₀ b hb q
  let hz₀ := GlobalFactory.lift_mem Δ F ((A).symm c)
  exact (componentCuspEquiv_same_ambient_label Δ κ z z₀ hz hz₀ b hb q).symm.trans
    (native_marked_cusp_class_of_label Δ κ hi hs hd hf β c q₀).symm


/-- The intrinsic pair and the total number of true marked ends can be
read at the caller's literal placed lift of the original chamber. -/
theorem native_arbitrary_lift_standard_pair
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    let c := A (factoryVertex Δ F z hz)
    Nonempty (PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hS hD z hz hf) ((D).genus c) ((D).boundaryCount c)) ∧
      Nat.card (markedIndex Δ F z) = (D).boundaryCount c := by
  let v := factoryVertex Δ F z hz
  let c := A v
  let z₀ := GlobalFactory.lift Δ F ((A).symm c)
  let hz₀ := GlobalFactory.lift_mem Δ F ((A).symm c)
  have hImage : ambientComponentImage Δ F z = ambientComponentImage Δ F z₀ :=
    (factory_image_eq Δ F z hz).trans (congrArg (ambientComponentImage Δ F ∘ GlobalFactory.lift Δ F)
      ((A).symm_apply_apply v).symm)
  obtain ⟨b,hb⟩ := exists_sameImageTransporter Δ F F z z₀ hz hImage
  let H := (closedPieceConjugacy Δ F F z z₀ b hb).toHomeomorph
  let Hb := H.subtype (closedPieceConjugacy_boundary Δ F F z z₀ b hb)
  have hB := Nat.card_congr (connectedComponentsEquiv Hb)
  have hC := Nat.card_congr (componentCuspEquiv Δ F F z z₀ b hb)
  have hG := genus_eq_of_same_ambientComponentImage Δ hf F F z z₀ hz hz₀ hS hD hS hD hImage
  obtain ⟨M,m,P,hm,_,hCount,_,_,_⟩ := OriginalBD.borderedGeometry_genus_semantics Δ F z hz hf hS hD
  obtain ⟨M₀,m₀,_,hm₀,_,hCount₀,_,hu₀,_⟩ :=
    OriginalBD.borderedGeometry_genus_semantics Δ F z₀ hz₀ hf hS hD
  obtain ⟨Q⟩ := native_marked_standard_pair Δ κ hi hs hd hf β c
  have hQ : PairModel (finiteCutCompactCore Δ F z₀ hz₀) M₀ ((D).genus c) ((D).boundaryCount c) := by
    rw [hm₀]
    exact Q
  have ⟨hGenus,hN⟩ := hu₀ _ _ hQ
  have hM : m = (D).boundaryCount c := by
    rw [hCount,hB,hC,← hCount₀,hN]
  have hGG := hG.trans hGenus.symm
  constructor
  · refine ⟨?_⟩
    simpa only [hm,hM,hGG] using P
  · let : Finite (ConnectedComponents (boundary (pieceGroup Δ F z) (pieceDomain Δ F z))) :=
      finite_cut_boundary_components Δ F hS hD z hz
    let : Finite (ParabolicCuspClass (pieceGroup Δ F z)) := finite_finiteCutCuspClasses Δ F z hz hf
    rw [show Nat.card (markedIndex Δ F z) = m from Nat.card_sum.trans hCount.symm,hM]

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
