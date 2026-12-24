import Papers.WP.Proof.Local.GenuineCutModuli.OriginalPieceMarkingRegluing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedSeamDeckReadout
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedCuspBinding

/-! Repeat the exact original closed-piece construction on each vertex.
The reglued ambient lift fixes the original labelled positive peripheral
and oriented seam classes. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open MarkedCut WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge GlobalFactory ConvexDomain

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "F" => orderedCut Δ κ
local notation "z" c:max => GlobalFactory.lift Δ F ((componentEquiv Δ κ hi hs hd hf β).symm c)
local notation "hz" c:max => lift_mem Δ F ((componentEquiv Δ κ hi hs hd hf β).symm c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "Ω" c:max => pieceGroup Δ F (z c)
local notation "U" c:max => cutComponent Δ F (z c)
local notation "X" c:max => Space (Ω c) (C c)
local notation "π" => OrbitSurface.projection Δ
local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "ι" c:max => Subgroup.inclusion (pieceGroup_le Δ F (z c))
local notation "p" e:max => (deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck

/-- Simultaneous relative actions on every actual original child extend
to an oriented parent marking preserving the exact positive cusp labels
and oriented closed seam words. Each prescribed action is retained up
to the actual deck change of lift at that child. -/
theorem exists_original_reglued_family_preserving_oriented_classes
    (M : ∀ c : Fin (D).components, Ω c ≃* Ω c)
    (hMark : ∀ c, ∃ (f : X c ≃ₜ X c) (G : ℍ ≃ₜ ℍ),
      IsotopicToIdentity G ∧ MapsTo G (U c) (U c) ∧
      (∀ x : X c, x.val ∈ frontier (imageDomain (Ω c) (C c)) → f x = x) ∧
      (∀ (x : C c) (hx : G x.val ∈ C c), f (restrictedProjection _ _ x) =
        restrictedProjection _ _ ⟨G x.val,hx⟩) ∧
      ∀ (a : Ω c) x, G (a • x) = M c a • G x)
    (hCusp : ∀ c (j : ParabolicCuspClass (Ω c)), ∃ a : Ω c,
      M c (positiveCuspPrimitive (Ω c) j) = a * positiveCuspPrimitive (Ω c) j * a⁻¹) :
    ∃ (H : OrbitSurface Δ ≃ₜ OrbitSurface Δ) (A : ℍ ≃ₜ ℍ) (E : Δ ≃* Δ),
      IsotopicToIdentity A ∧ (∀ y, π (A y) = H (π y)) ∧
      (∀ (a : Δ) y, A (a • y) = E a • A y) ∧
      (∀ e t, H (π ((Classes.representative Δ (κ e)).axis t)) =
        π ((Classes.representative Δ (κ e)).axis t)) ∧
      (∀ e, ∃ a : Δ, E (p e) = a * p e * a⁻¹) ∧
      (∀ j, ∃ a : Δ, E (positiveCuspPrimitive Δ (β j)) = a * positiveCuspPrimitive Δ (β j) * a⁻¹) ∧
      ∀ c, ∃ d : Δ, ∀ a : (Ω c), E ((ι c) a) = d * (ι c) (M c a) * d⁻¹ := by
  classical
  choose f G hIso hMap hFix hProject hDeck using hMark
  let e : S ≃ S := Equiv.sigmaCongrRight (fun c => (f c).toEquiv)
  let f₀ := e.toHomeomorphOfContinuousOpen
    (continuous_sigma fun c => (continuous_sigmaMk.comp (f c).continuous))
    (isOpenMap_sigma.mpr fun c => isOpenMap_sigmaMk.comp (f c).isOpenMap)
  have hSide (i : Fin r) (j : Fin 2) (u : AddCircle (Classes.length Δ (κ i))) :
      f₀ (side Δ κ hi hs hd hf β i j u) = side Δ κ hi hs hd hf β i j u := by
    change (⟨_,f _ (sidePoint Δ κ hi hs hd hf β i j u)⟩ : S) = _
    exact congrArg (Sigma.mk _) (hFix _ _ (sidePoint_boundary Δ κ hi hs hd hf β i j u))
  obtain ⟨H,A,E,hA,hProj,hE,hAxes,hLocal⟩ :=
    exists_original_regluing_of_relative_piece_markings Δ κ hi hs hd hf β f₀ hSide
      G M hIso hMap
      (fun c x hx => congrArg (Sigma.mk c) (hProject c x hx)) hDeck
  refine ⟨H,A,E,hA,hProj,hE,hAxes,?_,?_,hLocal⟩
  · intro i
    have hLen := (Classes.length_pos Δ (κ i)).ne'
    have h := original_oriented_seam_deck_readout Δ Δ (κ i) (κ i) false A E hE
      (fun t => by
        simpa only [Bool.false_eq_true,ite_false,one_zsmul,inv_mul_cancel₀ hLen,mul_one] using
          (hProj ((Classes.representative Δ (κ i)).axis t)).trans (hAxes i t))
    simpa only [Bool.false_eq_true,ite_false] using h
  · intro i
    let c := (D).cuspVertex i
    let e := nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c
    let j := e.symm ⟨i,rfl⟩
    have hLabel : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,rfl⟩)
    have hClass : finiteCutCuspClassMap Δ F (z c) (hz c) j = β i :=
      (native_marked_cusp_class_of_label Δ κ hi hs hd hf β c j).symm.trans (congrArg β hLabel)
    obtain ⟨a,ha⟩ := native_positive_cusp_ambient_conjugacy Δ F (z c) (hz c) j
    obtain ⟨b,hb⟩ := hCusp c j
    obtain ⟨d,hd⟩ := hLocal c
    rw [hClass] at ha
    let u := positiveCuspPrimitive (Ω c) j
    let v := positiveCuspPrimitive Δ (β i)
    have hEq : E v = (E a)⁻¹ * E ((ι c) u) * E a := by
      rw [show (ι c) u = a*v*a⁻¹ from ha,map_mul,map_mul,map_inv]
      group
    refine ⟨(E a)⁻¹*d*(ι c) b*a,?_⟩
    rw [hEq,hd,hb,map_mul,map_mul,map_inv,show (ι c) u = a*v*a⁻¹ from ha]
    dsimp only [v]
    group

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
