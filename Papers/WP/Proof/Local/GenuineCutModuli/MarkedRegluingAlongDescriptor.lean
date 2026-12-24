import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientChamberDeck
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedCuspBinding
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedSeamCompatibility
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRegluingMobiusGerm

/-! Glue the actual ordered geodesic pieces across their actual paired
seams under a prescribed original descriptor isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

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
local notation "L" c:max => physicalPeriod Δ F hS hD (z c) (hz c)
local notation "L'" c:max => physicalPeriod Λ F' hS' hD' (z' c) (hz' c)
local notation "T" c:max => actualTargetClosedCylinderEnds Δ F hS hD (z c) (hz c)
local notation "T'" c:max => actualTargetClosedCylinderEnds Λ F' hS' hD' (z' c) (hz' c)
local notation "X" c:max => Space (Γ c) (C c)
local notation "X'" c:max => Space (Γ' c) (C' c)
local notation "S" => Pieces Δ κ hi hs hd hf β
local notation "S'" => Pieces Λ η ji js jd jf γ
local notation "s" => side Δ κ hi hs hd hf β
local notation "s'" => side Λ η ji js jd jf γ
local notation "ell" e:max => Classes.length Δ (κ e)
local notation "ell'" e:max => Classes.length Λ (η e)

local notation "κψ" b:max => nativeMarkedCuspComparison Δ Λ κ hi hs hd hf β η ji js jd jf γ b
local notation "π" => OrbitSurface.projection Δ
local notation "π'" => OrbitSurface.projection Λ

/-- An isomorphism of the literal ordered cut descriptions is realized
by an oriented ambient marking. It carries the original geodesics by the
specified signs and the labelled sufficiently deep original cusp tails. -/
theorem exists_marked_original_regluing_with_reference_pants
    (b : MulticurveCutData.Isomorphism D E)
    (hReference : ∀ c : Fin (D).components,
      ∃ (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val ((D).boundaryCount c)),
        Nonempty (ReferencePants R₀ P₀ ((D).genus c))) :
    ∃ (H : OrbitSurface Δ ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ),
      IsotopicToIdentity G ∧ (∀ y, π' (G y) = H (π y)) ∧
      (∀ (δ : Δ) y, G (δ • y) = M δ • G y) ∧
      (∀ (e : Fin r) (t : ℝ), H (π ((Classes.representative Δ (κ e)).axis t)) =
        π' ((Classes.representative Λ (η e)).axis
          (((if b.flip e then -1 else (1 : ℤ)) • t) * ((ell e)⁻¹ * ell' e)))) ∧
      (∀ (c : Fin (D).components) (i : ParabolicCuspClass (Γ c)), ∃ R : ℝ,
        ∀ p : (T c).ends (.inr i), R ≤ (((T c).chart (.inr i)) p).1.val →
          H (ambientMap Δ F (z c) p.val) ∈ ambientMap Λ F' (z' (b.vertexEquiv c)) ''
            (T' (b.vertexEquiv c)).ends (.inr ((κψ b) c i))) ∧
      ∀ i : Fin n, ∃ δ : Λ, M (positiveCuspPrimitive Δ (β i)) = δ * positiveCuspPrimitive Λ (γ i) * δ⁻¹ := by
  classical
  choose R₀ P₀ h₀ using hReference
  choose f g K w q x hIso hx hGerm hMaps hLocalProjection hK hCusp hW hAngle using fun c =>
    exists_native_marked_chamber_angular_comparison_of_reference_pants Δ Λ κ hi hs hd hf β
      η ji js jd jf γ b c (Classical.choice (h₀ c))
  let f₀ := markedPieceMap Δ Λ κ hi hs hd hf β η ji js jd jf γ b f
  let phase := markedOriginalSeamPhase Δ Λ κ η b.flip
  have hSide := marked_piece_map_matches_original_seams Δ Λ κ hi hs hd hf β η ji js jd jf γ b
    f g hIso hMaps hLocalProjection w hW hAngle
  let H := actualRegluingTransport Δ Λ κ hi hs hd hf β η ji js jd jf γ f₀ (Equiv.refl _) (descriptorSidePermutation b) phase hSide
  obtain ⟨c₀,_⟩ := componentSupport_cover Δ κ hi hs hd hf β UpperHalfPlane.I
  have hCommon : ∀ᶠ y in 𝓝 (x c₀),
      ∃ (hy : y ∈ C c₀) (hy' : q c₀ • y ∈ C' (b.vertexEquiv c₀)),
        f₀ ⟨c₀,restrictedProjection _ _ ⟨y,hy⟩⟩ =
          ⟨b.vertexEquiv c₀,restrictedProjection _ _ ⟨q c₀ • y,hy'⟩⟩ := by
    filter_upwards [hGerm c₀,(cutComponent_open Δ F (z c₀)).mem_nhds (hx c₀)] with y hyG hy
    have hy' : q c₀ • y ∈ C' (b.vertexEquiv c₀) := hyG ▸ subset_closure (hMaps c₀ hy)
    refine ⟨subset_closure hy,hy',congrArg (Sigma.mk (b.vertexEquiv c₀)) (Subtype.ext ?_)⟩
    exact (hLocalProjection c₀ ⟨y,subset_closure hy⟩).symm.trans
      (congrArg (OrbitSurface.projection (Γ' (b.vertexEquiv c₀))) hyG)
  obtain ⟨G,M,hG,_,hProjection,hDeck⟩ := actual_regluing_transport_oriented_mobius_germ
    Δ Λ κ hi hs hd hf β η ji js jd jf γ f₀ (Equiv.refl _) (descriptorSidePermutation b) phase hSide c₀ (b.vertexEquiv c₀) (q c₀) (x c₀) hCommon
  refine ⟨H,G,M,hG,hProjection,hDeck,?_,?_,?_⟩
  · intro e t
    have h := actualRegluingTransport_ambientPoint Δ Λ κ hi hs hd hf β η ji js jd jf γ
      f₀ (Equiv.refl _) (descriptorSidePermutation b) phase hSide (s e 0 (t : AddCircle (ell e)))
    change H (ambientPoint Δ κ hi hs hd hf β (s e 0 (t : AddCircle (ell e)))) =
      ambientPoint Λ η ji js jd jf γ (f₀ (s e 0 (t : AddCircle (ell e)))) at h
    rw [hSide,side_ambient_real,markedOriginalSeamPhase_apply,← AddCircle.coe_zsmul,
      AddCircle.homeomorphAddCircle_apply_mk,side_ambient_real] at h
    exact h
  · intro c i
    obtain ⟨R,hR⟩ := hCusp c i
    refine ⟨R,fun p hp => ?_⟩
    obtain ⟨hpC,q,hq,_⟩ := hR p hp
    have hTail := hq ▸ q.property
    let p₀ : X c := ⟨p.val,hpC⟩
    have h := actualRegluingTransport_ambientPoint Δ Λ κ hi hs hd hf β η ji js jd jf γ
      f₀ (Equiv.refl _) (descriptorSidePermutation b) phase hSide (⟨c,p₀⟩ : S)
    change H (ambientMap Δ F (z c) p.val) = ambientMap Λ F' (z' (b.vertexEquiv c)) (f c p₀).val at h
    exact ⟨(f c p₀).val,hTail,h.symm⟩
  · intro i
    let c := (D).cuspVertex i
    let d := b.vertexEquiv c
    let e₀ := nativeMarkedCuspFiberEquiv Δ κ hi hs hd hf β c
    let e₁ := nativeMarkedCuspFiberEquiv Λ η ji js jd jf γ d
    let i₀ := e₀.symm ⟨i,rfl⟩
    let i₁ := (κψ b) c i₀
    have hI₀ : (e₀ i₀).val = i := congrArg Subtype.val (e₀.apply_symm_apply ⟨i,rfl⟩)
    have hI₁ : (e₁ i₁).val = i := (native_marked_cusp_comparison_same_ambient_label
      Δ Λ κ hi hs hd hf β η ji js jd jf γ b c i₀).trans hI₀
    let a₀ := finiteCutCoreDepth Δ F (z c) (hz c)
    let a₁ := finiteCutCoreDepth Λ F' (z' d) (hz' d)
    let hA₀ := finiteCutCoreDepth_pos Δ F (z c) (hz c)
    let hA₀' := finiteCutCoreDepth_lt_quarter Δ F (z c) (hz c)
    let hA₁ := finiteCutCoreDepth_pos Λ F' (z' d) (hz' d)
    let hA₁' := finiteCutCoreDepth_lt_quarter Λ F' (z' d) (hz' d)
    let S₀ := actualClosedCuspCylinders (Γ c) a₀ hA₀ hA₀'
    let S₁ := actualClosedCuspCylinders (Γ' d) a₁ hA₁ hA₁'
    let iSrc := Subgroup.inclusion (pieceGroup_le Δ F (z c))
    let iTgt := Subgroup.inclusion (pieceGroup_le Λ F' (z' d))
    let Hloc := originalSLOrbitHomeomorph (Γ c) (Γ' d) (g c) (K c) (hK c)
    have hLocProj (y : ℍ) : OrbitSurface.projection (Γ' d) (g c y) =
        Hloc (OrbitSurface.projection (Γ c) y) :=
      (originalSLOrbitHomeomorph_projection (Γ c) (Γ' d) (g c) (K c) (hK c) y).symm
    have hBody (p : X c) : Hloc p.val = (f c p).val := by
      obtain ⟨y,hy,hyEq⟩ := p.property
      have hP : restrictedProjection (Γ c) (C c) ⟨y,hy⟩ = p := Subtype.ext hyEq
      rw [← hyEq,← hLocProj,hLocalProjection c ⟨y,hy⟩,hP]
    obtain ⟨R,hR⟩ := hCusp c i₀
    have hRad (p : (S₀).ends i₀) (hp : max R 0 ≤ ((S₀).chart i₀ p).1.val) :
        ∃ q : (S₁).ends i₁, q.val = Hloc p.val ∧ ((S₁).chart i₁ q).1 = ((S₀).chart i₀ p).1 := by
      obtain ⟨hpC,q,hq,hr⟩ := hR p ((le_max_left _ _).trans hp)
      exact ⟨q,hq.trans (hBody ⟨p.val,hpC⟩).symm,hr⟩
    obtain ⟨ξ,hξ⟩ := original_cusp_positive_primitive_conjugacy (Γ c) (Γ' d)
      a₀ hA₀ hA₀' i₀ a₁ hA₁ hA₁' i₁ Hloc (g c) (K c) (hIso c) hLocProj (hK c)
      (max R 0) (le_max_right _ _) hRad
    have hAmbientProj (y : ℍ) (hy : y ∈ cutComponent Δ F (z c)) :
        OrbitSurface.projection Λ (G y) = OrbitSurface.projection Λ (g c y) := by
      let p := restrictedProjection (Γ c) (C c) ⟨y,subset_closure hy⟩
      have he := actualRegluingTransport_ambientPoint Δ Λ κ hi hs hd hf β η ji js jd jf γ
        f₀ (Equiv.refl _) (descriptorSidePermutation b) phase hSide (⟨c,p⟩ : S)
      change H (OrbitSurface.projection Δ y) = ambientMap Λ F' (z' d) (f c p).val at he
      have hP : OrbitSurface.projection (Γ' d) (g c y) = (f c p).val := hLocalProjection c ⟨y,subset_closure hy⟩
      rw [hProjection,he,← hP,ambientMap_project]
    obtain ⟨δ,hδ⟩ := original_ambient_chamber_deck_conjugacy Δ Λ F (z c) (hz c) (Γ' d)
      (pieceGroup_le Λ F' (z' d)) G (g c) M (K c) hDeck (hK c) hAmbientProj
    obtain ⟨α₀,hα₀⟩ := native_positive_cusp_ambient_conjugacy Δ F (z c) (hz c) i₀
    obtain ⟨α₁,hα₁⟩ := native_positive_cusp_ambient_conjugacy Λ F' (z' d) (hz' d) i₁
    have hClass₀ : finiteCutCuspClassMap Δ F (z c) (hz c) i₀ = β i :=
      (native_marked_cusp_class_of_label Δ κ hi hs hd hf β c i₀).symm.trans (congrArg β hI₀)
    have hClass₁ : finiteCutCuspClassMap Λ F' (z' d) (hz' d) i₁ = γ i :=
      (native_marked_cusp_class_of_label Λ η ji js jd jf γ d i₁).symm.trans (congrArg γ hI₁)
    rw [hClass₀] at hα₀
    rw [hClass₁] at hα₁
    let w := (M α₀)⁻¹ * δ * iTgt ξ * α₁
    refine ⟨w,?_⟩
    have hEq : M (positiveCuspPrimitive Δ (β i)) =
        (M α₀)⁻¹ * M (iSrc (positiveCuspPrimitive (Γ c) i₀)) * M α₀ := by
      rw [show iSrc (positiveCuspPrimitive (Γ c) i₀) = _ from hα₀,map_mul,map_mul,map_inv]
      group
    rw [hEq,hδ,hξ,map_mul,map_mul,map_inv,show iTgt (positiveCuspPrimitive (Γ' d) i₁) = _ from hα₁]
    dsimp only [w,iTgt]
    group

universe u v w
variable {P₀ : WP.PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}

/-- An isomorphism of the literal ordered cut descriptions is realized
by an oriented ambient marking. It carries the original geodesics by the
specified signs and the labelled sufficiently deep original cusp tails. -/
theorem exists_marked_original_regluing_with_positive_cusps
    (b : MulticurveCutData.Isomorphism D E) (W₀ : ClassicalWPSource B)
    (st : ∀ c : Fin (D).components, WP.Stable ((D).genus c) ((D).boundaryCount c)) :
    ∃ (H : OrbitSurface Δ ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ),
      IsotopicToIdentity G ∧ (∀ y, π' (G y) = H (π y)) ∧
      (∀ (δ : Δ) y, G (δ • y) = M δ • G y) ∧
      (∀ (e : Fin r) (t : ℝ), H (π ((Classes.representative Δ (κ e)).axis t)) =
        π' ((Classes.representative Λ (η e)).axis
          (((if b.flip e then -1 else (1 : ℤ)) • t) * ((ell e)⁻¹ * ell' e)))) ∧
      (∀ (c : Fin (D).components) (i : ParabolicCuspClass (Γ c)), ∃ R : ℝ,
        ∀ p : (T c).ends (.inr i), R ≤ (((T c).chart (.inr i)) p).1.val →
          H (ambientMap Δ F (z c) p.val) ∈ ambientMap Λ F' (z' (b.vertexEquiv c)) ''
            (T' (b.vertexEquiv c)).ends (.inr ((κψ b) c i))) ∧
      ∀ i : Fin n, ∃ δ : Λ, M (positiveCuspPrimitive Δ (β i)) = δ * positiveCuspPrimitive Λ (γ i) * δ⁻¹ :=
  exists_marked_original_regluing_with_reference_pants Δ Λ κ hi hs hd hf β η ji js jd jf γ b
    (fun c => let reference := W₀.typeData ((D).genus c) ((D).boundaryCount c) (st c)
      ⟨reference.reference,reference.referencePeripheral,⟨reference.pants⟩⟩)

/-- The original whole geometric cut comparison, preserving its exact
signed seams and its actual labelled deep cusp ends. -/
theorem exists_marked_original_regluing
    (b : MulticurveCutData.Isomorphism D E) (W₀ : ClassicalWPSource B)
    (st : ∀ c : Fin (D).components, WP.Stable ((D).genus c) ((D).boundaryCount c)) :
    ∃ (H : OrbitSurface Δ ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ),
      IsotopicToIdentity G ∧ (∀ y, π' (G y) = H (π y)) ∧
      (∀ (δ : Δ) y, G (δ • y) = M δ • G y) ∧
      (∀ (e : Fin r) (t : ℝ), H (π ((Classes.representative Δ (κ e)).axis t)) =
        π' ((Classes.representative Λ (η e)).axis
          (((if b.flip e then -1 else (1 : ℤ)) • t) * ((ell e)⁻¹ * ell' e)))) ∧
      ∀ (c : Fin (D).components) (i : ParabolicCuspClass (Γ c)), ∃ R : ℝ,
        ∀ p : (T c).ends (.inr i), R ≤ (((T c).chart (.inr i)) p).1.val →
          H (ambientMap Δ F (z c) p.val) ∈ ambientMap Λ F' (z' (b.vertexEquiv c)) ''
            (T' (b.vertexEquiv c)).ends (.inr ((κψ b) c i)) := by
  obtain ⟨H,G,M,hIso,hProj,hDeck,hAxes,hEnds,_⟩ :=
    exists_marked_original_regluing_with_positive_cusps Δ Λ κ hi hs hd hf β η ji js jd jf γ b W₀ st
  exact ⟨H,G,M,hIso,hProj,hDeck,hAxes,hEnds⟩

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
