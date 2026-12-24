import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceCuspReadout

/-! A prescribed original ambient cusp label determines its conjugacy
class inside the same actual cut component. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.WPSource WP.V5.CutCoreDictionary WP.V5.CutComponentFamily WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Local.CosetUnfolding WP.V5.ActualCutFibre WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

universe u v w

private theorem deck_conjugate_of_sameBoundary {C : QuotientSurface.{u}} {Λ : SurfaceGroup}
    (hΛ : Λ.val.group = sourceDeck C) (d e : Deck Λ)
    (h : SameBoundaryDeckClass C (pslToIsometryHom (d : PSL2)) (e : PSL2)) :
    pslConjugateOrInverse d e := by
  obtain ⟨α, hα⟩ := h
  let q := (sourceDeckEquiv C).symm α
  let β : Deck Λ := ⟨q.val, by
    change q.val ∈ Λ.val.group
    rw [hΛ]
    exact q.property⟩
  have hq : pslToIsometryHom (β : PSL2) = (α : DeckIsometry) :=
    congrArg Subtype.val ((sourceDeckEquiv C).apply_symm_apply α)
  apply pslConjugate_symm
  refine ⟨β, ?_⟩
  rcases hα with hp | hp
  · left
    apply Subtype.ext
    apply pslToIsometryHom_injective
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hq]
    exact hp
  · right
    apply Subtype.ext
    apply pslToIsometryHom_injective
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hq]
    simpa only [map_inv] using hp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {B₀ : SourceBundle A hc} (W₀ : ClassicalWPSource B₀)
  {g n r : ℕ} (hg : Stable g n) (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local instance cuspDescentDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance cuspDescentFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

variable (p : ActualPoint A hc β D W) (c : Fin (actualDescriptor A hc β D W p).components)

local notation "B" => A.model g n p.1
local notation "hComp" => hc g n p.1
local notation "hReg" => B₀.regularity g n hg p.1
local notation "l" => chosenSourceLift (B).surface
local notation "κ" => nativeTuple B hComp l p.2.val
local notation "hInj" => nativeTuple_injective B hComp l p.2.val
local notation "hSimple" => nativeTuple_simple B hComp l p.2.val
local notation "hDisjoint" => nativeTuple_disjoint B hComp l p.2.val
local notation "N" => actualPiece A hc β D W p c
local notation "Γ" => componentGroup B hComp hReg l κ hInj hSimple hDisjoint (β p.1) c
local notation "cusps" => componentCusps B hComp hReg l κ hInj hSimple hDisjoint (β p.1) c
local notation "x" => (actualLengths A hc β D W p).val

include B₀ hg in
/-- The distinguished actual cusp transformation of the literal component,
independent of the chosen descriptor labelling. -/
def nativePieceCuspDeckIsometry (j : Fin (N).model.cusps) : DeckIsometry :=
  pslToIsometryHom ((cusps).generator j : PSL2)

/-- A represented original cusp word with its given ambient label has the
canonical intrinsic cusp class on this very cut component. -/
theorem nativePieceCusp_sameBoundary_of_ambient
    (a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D W p) D)
    (ρ : PieceRepresentation W₀ D st x (a.vertexEquiv c))
    (C : CoreCoordinateRealization (N).model.surface (WP.V5.Local.BorderedWP.markedImage ρ))
    (j : Fin (N).model.cusps) :
    let k := cuspEquiv B hComp l κ hInj hSimple hDisjoint (β p.1) c j
    let i := targetBoundaryIndex A hc β D W p a c (Sum.inl k)
    let q := C.coordinate * ρ.val.hom ((pieceReference W₀ D st (a.vertexEquiv c)).generator i) *
      C.coordinate⁻¹
    SameBoundaryDeckClass (B).surface (pslToIsometryHom q)
      ((l).equivalence (cuspClassPrimitive (l).group (β p.1 k.val)).val : PSL2) →
    SameBoundaryDeckClass (N).model.surface (nativePieceCuspDeckIsometry A hc (B₀ := B₀) hg D W β p c j) q := by
  intro k i q hAmb
  let F := MarkedCut.orderedCut (l).group κ
  let z := componentPoint B hComp l κ hInj hSimple hDisjoint (β p.1) c
  let A₀ := sourceGroup (B).surface hReg
  let hv := (MarkedCut.componentEquiv (l).group κ hInj hSimple hDisjoint
    (source_lift_finite_area (B).surface hComp l) (β p.1)).symm c
  let hz := GlobalFactory.lift_mem (l).group F hv
  have hNative : sourceDeck (N).model.surface = (Γ).val.group := by
    change sourceDeck (finiteCutQuotientSurface (l).group
      (source_lift_finite_area (B).surface hComp l) F
      (MarkedCut.orderedCut_simple (l).group κ hSimple)
      (MarkedCut.orderedCut_disjoint (l).group κ hDisjoint) z hz) =
      (cutSurface A₀ l F z).val.group
    exact actual_sourceDeck A₀ l F z (source_lift_finite_area (B).surface hComp l)
      (MarkedCut.orderedCut_simple (l).group κ hSimple)
      (MarkedCut.orderedCut_disjoint (l).group κ hDisjoint) hz
  have hQ : (WP.V5.Local.BorderedWP.markedImage ρ).val.group.map
      (MulAut.conj C.coordinate).toMonoidHom = (Γ).val.group := by
    rw [← hNative, sourceDeck, C.group_eq, Subgroup.comap_map_eq_self_of_injective
      pslToIsometryHom_injective]
  let e : Deck (WP.V5.Local.BorderedWP.markedImage ρ) :=
    ⟨ρ.val.hom ((pieceReference W₀ D st (a.vertexEquiv c)).generator i),
      ⟨(pieceReference W₀ D st (a.vertexEquiv c)).generator i, rfl⟩⟩
  let ePlaced := conjugateDeckEquiv (WP.V5.Local.BorderedWP.markedImage ρ) Γ C.coordinate hQ e
  let inc := Subgroup.inclusion (subgroupPSL_le A₀ (cutStabilizer A₀ l F z))
  let out : Deck A₀ := (l).equivalence (cuspClassPrimitive (l).group (β p.1 k.val)).val
  have hAmb' : pslConjugateOrInverse (inc ePlaced) out :=
    deck_conjugate_of_sameBoundary (Λ := A₀) rfl (inc ePlaced) out hAmb
  have hLocal : pslConjugateOrInverse ePlaced ((cusps).generator j) :=
    actual_reindexed_piece_cusp_of_transported_labels A hc W₀ D W β st hg p a c
      ρ C.coordinate hQ j hAmb'
  let b : (N).model.surface.Γ :=
    ⟨pslToIsometryHom ((cusps).generator j : PSL2), by
      change ((cusps).generator j : PSL2) ∈ sourceDeck (N).model.surface
      rw [hNative]
      exact ((cusps).generator j).property⟩
  exact sameBoundary_of_pslConjugate (N).model.surface Γ hNative.ge ePlaced ((cusps).generator j)
    b rfl hLocal

end WP.V5.GenuineChildCut
