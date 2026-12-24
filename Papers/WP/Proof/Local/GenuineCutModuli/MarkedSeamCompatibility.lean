import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedChamberAngularComparison
import Papers.WP.Proof.Topology.ActualNaturalRegluingHomeomorph
import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedSideSign
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalScalarSeamTransport

/-! The prescribed original descriptor isomorphism forces the two actual
cut sides to use the same signed geometric sewing parameter. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Function Filter _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open MarkedCut

open WP.V5.Local.FN WP.Topology WP.Geometry.HyperbolicCusps PrimitiveAxisBridge ConvexDomain GlobalFactory PhysicalCuspLabels IntrinsicBoundary
open WP.Geometry.HyperbolicGaussBonnet WP.External WP.External.HyperbolicPacking
open WP.V5.GenuineChildCut WP.V5.Local.MarkedReference
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (η : Fin r → Classes.Primitive Λ) (ji : Injective η)
  (js : ∀ e, InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (η e)).axis)
    (Ico 0 (Classes.length Λ (η e))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (η i)) (Classes.trace Λ (η j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin n ≃ ParabolicCuspClass Λ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "E" => cutData Λ η ji js jd jf γ
local notation "F" => orderedCut Δ κ
local notation "F'" => orderedCut Λ η
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "hS'" => orderedCut_simple Λ η js
local notation "hD'" => orderedCut_disjoint Λ η jd
local notation "a" c:max => (componentEquiv Δ κ hi hs hd hf β).symm c
local notation "a'" c:max => (componentEquiv Λ η ji js jd jf γ).symm c
local notation "z" c:max => GlobalFactory.lift Δ F (a c)
local notation "z'" c:max => GlobalFactory.lift Λ F' (a' c)
local notation "hz" c:max => lift_mem Δ F (a c)
local notation "hz'" c:max => lift_mem Λ F' (a' c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "C'" c:max => pieceDomain Λ F' (z' c)
local notation "Γ" c:max => pieceGroup Δ F (z c)
local notation "Γ'" c:max => pieceGroup Λ F' (z' c)
local notation "J" c:max => markedIndex Δ F (z c)
local notation "J'" c:max => markedIndex Λ F' (z' c)
local notation "P" c:max => ConnectedComponents (boundary (Γ c) (C c))
local notation "P'" c:max => ConnectedComponents (boundary (Γ' c) (C' c))
local notation "L" c:max => physicalPeriod Δ F hS hD (z c) (hz c)
local notation "L'" c:max => physicalPeriod Λ F' hS' hD' (z' c) (hz' c)
local notation "T" c:max => actualTargetClosedCylinderEnds Δ F hS hD (z c) (hz c)
local notation "T'" c:max => actualTargetClosedCylinderEnds Λ F' hS' hD' (z' c) (hz' c)
local notation "X" c:max => Space (Γ c) (C c)
local notation "X'" c:max => Space (Γ' c) (C' c)
local notation "χ" c:max => (fun k : P c => fun t : AddCircle ((L c) k) =>
  (physicalCircle Δ F hS hD (z c) (hz c) k t).val.val)
local notation "χ'" c:max => (fun k : P' c => fun t : AddCircle ((L' c) k) =>
  (physicalCircle Λ F' hS' hD' (z' c) (hz' c) k t).val.val)

local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "S'" => Pieces Λ η ji js jd jf γ
local notation "s" => side Δ κ hi hs hd hf β
local notation "s'" => side Λ η ji js jd jf γ
local notation "a₀" e:max j:max => sideIndex Δ κ hi hs hd hf β e j
local notation "a₁" e:max j:max => sideIndex Λ η ji js jd jf γ e j
local notation "q₀" e:max j:max => physicalIndex Δ F (z (a₀ e j)) (hz (a₀ e j)) hf hS hD
  (sideBoundaryIndex Δ κ hi hs hd hf β e j)
local notation "q₁" e:max j:max => physicalIndex Λ F' (z' (a₁ e j)) (hz' (a₁ e j)) jf hS' hD'
  (sideBoundaryIndex Λ η ji js jd jf γ e j)
local notation "ell" e:max => Classes.length Δ (κ e)
local notation "ell'" e:max => Classes.length Λ (η e)

local notation "κφ" b:max => nativeMarkedPhysicalComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b

/-- The finite dependent sum carries exactly the simultaneous native
closed chamber homeomorphisms along the original vertex labels. -/
def markedPieceMap (b : MulticurveCutData.Isomorphism D E)
    (f : ∀ c : Fin (D).components, X c ≃ₜ X' (b.vertexEquiv c)) : S ≃ₜ S' := by
  let e : S ≃ S' := Equiv.sigmaCongr b.vertexEquiv (fun c => (f c).toEquiv)
  refine e.toHomeomorphOfContinuousOpen (continuous_sigma fun c => ?_) (isOpenMap_sigma.mpr fun c => ?_)
  · change Continuous (fun p : X c => (⟨b.vertexEquiv c,f c p⟩ : S'))
    exact continuous_sigmaMk.comp (f c).continuous
  · change IsOpenMap (fun p : X c => (⟨b.vertexEquiv c,f c p⟩ : S'))
    exact isOpenMap_sigmaMk.comp (f c).isOpenMap

/-- Both sides of one ordered seam are glued by the same signed
positive-period rescaling with no additional angular phase. -/
def markedOriginalSeamPhase (flip : Fin r → Bool) (e : Fin r) : AddCircle (ell e) ≃ₜ AddCircle (ell' e) :=
  (if flip e then Homeomorph.neg _ else Homeomorph.refl _).trans
    (AddCircle.homeomorphAddCircle (ell e) (ell' e) (Classes.length_pos Δ (κ e)).ne'
      (Classes.length_pos Λ (η e)).ne')

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ] in
theorem markedOriginalSeamPhase_apply (flip : Fin r → Bool) (e : Fin r) (p : AddCircle (ell e)) :
    markedOriginalSeamPhase Δ Λ κ η flip e p =
      AddCircle.homeomorphAddCircle (ell e) (ell' e) (Classes.length_pos Δ (κ e)).ne'
        (Classes.length_pos Λ (η e)).ne' ((if flip e then -1 else (1 : ℤ)) • p) := by
  cases hb : flip e <;> simp [markedOriginalSeamPhase,hb]

private theorem fin_two_angle_sign {D₀ E₀ : MulticurveCutData n r}
    (b : MulticurveCutData.Isomorphism D₀ E₀) (e : Fin r) (j : Fin 2) :
    (if finTwoEquiv j = finTwoEquiv (descriptorSidePermutation b e j) then (1 : ℤ) else -1) =
    if b.flip e then -1 else 1 := by
  change (if finTwoEquiv j = finTwoEquiv (if b.flip e then j.rev else j) then (1 : ℤ) else -1) = _
  cases b.flip e
  · simp
  · simp only [ite_true]
    fin_cases j <;> decide

private theorem marked_side_pair_from_native (b : MulticurveCutData.Isomorphism D E)
    (e : Fin r) (j : Fin 2) {d : Fin (E).components}
    (hSideIndex : d = a₁ e (descriptorSidePermutation b e j)) (i : P' d)
    (hIndex : (nativeMarkedPhysicalHalfSideEquiv Λ η ji js jd jf γ d i).val = (e,descriptorSidePermutation b e j))
    (f : X (a₀ e j) ≃ₜ X' d) (G : ℍ ≃ₜ ℍ)
    (hIso : IsotopicToIdentity G)
    (hMaps : MapsTo G (cutComponent Δ F (z (a₀ e j))) (cutComponent Λ F' (z' d)))
    (hProj : ∀ p : C (a₀ e j), OrbitSurface.projection (Γ' d) (G p.val) =
      (f (restrictedProjection (Γ (a₀ e j)) (C (a₀ e j)) p)).val)
    (w : ℤ) (hw : w = 1 ∨ w = -1)
    (hAngle : ∀ p : AddCircle ((L (a₀ e j)) (q₀ e j)),
      f ((χ (a₀ e j)) (q₀ e j) p) = (χ' d) i
        (AddCircle.homeomorphAddCircle ((L (a₀ e j)) (q₀ e j)) ((L' d) i)
          (physicalPeriod_pos Δ F hS hD (z (a₀ e j)) (hz (a₀ e j)) _).ne'
          (physicalPeriod_pos Λ F' hS' hD' (z' d) (hz' d) i).ne' (w • p)))
    (p : AddCircle (ell e)) :
    (⟨d,f (sidePoint Δ κ hi hs hd hf β e j p)⟩ : S') =
      s' e (descriptorSidePermutation b e j) (markedOriginalSeamPhase Δ Λ κ η b.flip e p) := by
  subst d
  have hi' : i = q₁ e (descriptorSidePermutation b e j) := by
    apply (nativeMarkedPhysicalHalfSideEquiv Λ η ji js jd jf γ (a₁ e (descriptorSidePermutation b e j))).injective
    apply Subtype.ext
    exact hIndex.trans (congrArg Subtype.val
      (marked_side_native_incidence Λ η ji js jd jf γ e (descriptorSidePermutation b e j))).symm
  subst i
  have hAngular := marked_side_angle_from_native Δ Λ κ hi hs hd hf β η ji js jd jf γ
    e j e (descriptorSidePermutation b e j) f w hAngle
  have hSign := (marked_side_oriented_angle_sign Δ Λ κ hi hs hd hf β η ji js jd jf γ
    e j e (descriptorSidePermutation b e j) f G hIso hMaps hProj w hw hAngular).trans (fin_two_angle_sign b e j)
  change (⟨_,f (sidePoint Δ κ hi hs hd hf β e j p)⟩ : S') =
    ⟨_,sidePoint Λ η ji js jd jf γ e (descriptorSidePermutation b e j) (markedOriginalSeamPhase Δ Λ κ η b.flip e p)⟩
  rw [hAngular,hSign,markedOriginalSeamPhase_apply]

/-- Each physical affine constituent matches exactly the named original
sewing map, on both half-sides of every edge including a loop. -/
theorem marked_piece_map_matches_original_seams
    (b : MulticurveCutData.Isomorphism D E)
    (f : ∀ c : Fin (D).components, X c ≃ₜ X' (b.vertexEquiv c)) (G : Fin (D).components → ℍ ≃ₜ ℍ)
    (hIso : ∀ c, IsotopicToIdentity (G c))
    (hMaps : ∀ c, MapsTo (G c) (cutComponent Δ F (z c)) (cutComponent Λ F' (z' (b.vertexEquiv c))))
    (hProj : ∀ (c) (p : C c), OrbitSurface.projection (Γ' (b.vertexEquiv c)) (G c p.val) =
      (f c (restrictedProjection (Γ c) (C c) p)).val)
    (w : ∀ c : Fin (D).components, P c → ℤ) (hw : ∀ c k, w c k = 1 ∨ w c k = -1)
    (hAngle : ∀ (c) (k : P c) (p : AddCircle ((L c) k)),
      f c ((χ c) k p) = (χ' (b.vertexEquiv c)) ((κφ b) c k)
        (AddCircle.homeomorphAddCircle ((L c) k) ((L' (b.vertexEquiv c)) ((κφ b) c k))
          (physicalPeriod_pos Δ F hS hD (z c) (hz c) k).ne'
          (physicalPeriod_pos Λ F' hS' hD' (z' (b.vertexEquiv c)) (hz' (b.vertexEquiv c)) ((κφ b) c k)).ne' (w c k • p))) :
    ∀ e j p, markedPieceMap Δ Λ κ hi hs hd hf β η ji js jd jf γ b f (s e j p) =
      s' e (descriptorSidePermutation b e j) (markedOriginalSeamPhase Δ Λ κ η b.flip e p) := by
  intro e j p
  let c := a₀ e j
  let i := (κφ b) c (q₀ e j)
  have hi' : (nativeMarkedPhysicalHalfSideEquiv Λ η ji js jd jf γ (b.vertexEquiv c) i).val = (e,descriptorSidePermutation b e j) := by
    change ((nativeMarkedPhysicalHalfSideEquiv Λ η ji js jd jf γ (b.vertexEquiv c))
      ((nativeMarkedPhysicalHalfSideEquiv Λ η ji js jd jf γ (b.vertexEquiv c)).symm
        (descriptorHalfSideFiberEquiv b c (nativeMarkedPhysicalHalfSideEquiv Δ κ hi hs hd hf β c (q₀ e j))))).val = _
    rw [Equiv.apply_symm_apply,marked_side_native_incidence]
    rfl
  exact marked_side_pair_from_native Δ Λ κ hi hs hd hf β η ji js jd jf γ b e j (b.edge_eq e j)
    i hi' (f c) (G c) (hIso c) (hMaps c) (hProj c) (w c (q₀ e j)) (hw c (q₀ e j))
    (hAngle c (q₀ e j)) p

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
