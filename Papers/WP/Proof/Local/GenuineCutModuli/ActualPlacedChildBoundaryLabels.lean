import Papers.WP.Proof.Local.GenuineCutModuli.PlacedMixedBoundaryReadout
import Papers.WP.Proof.Local.GenuineCutModuli.ActualHalfSideReadoutIsomorphism
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! The actual placed marked child family has one whole labelled
descriptor isomorphism matching all its intrinsic physical boundaries. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

variable {n r : ℕ} (D E : MulticurveCutData n r) (I : D.Isomorphism E)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (x : PositiveLengths r)
  (Λ : SurfaceGroup) (Γ : Fin E.components → SurfaceGroup)

local notation "Hs[" c "]" => {e : Fin r × Fin 2 // D.edgeVertex e = c}
local notation "Ht[" c "]" => {e : Fin r × Fin 2 // E.edgeVertex e = c}
variable (k : Fin E.components → ℕ)
  (B : ∀ c, BoundarySystem (Γ c) (k c))
  (ell : ∀ c, SL2Lift (Deck (Γ c))) [instDisc : ∀ c, DiscreteTopology (ell c).group]
  [instFree : ∀ c, IsCancelSMul (ell c).group ℍ]
  (hGeo : ∀ c, LocallyGeodesicBoundary (CoreCover.coreDomain (Deck (Γ c))))
  (q : Fin D.components → PSL2)
  (hSub : ∀ c, Deck (Γ c) ≤ Deck Λ)

local notation "U" => I.vertexEquiv
local notation "ix[" c "," s "]" => Fintype.equivFin (D.Boundary c) (Sum.inr s)
local notation "src[" ρ₀ "," hq₀ ";" c "," s "]" =>
  placedMarkedDeckEquiv (ρ₀ c) (Γ (U c)) (q c) (hq₀ c)
    ((pieceReference W₀ D st c).generator (ix[c,s]))

include ell instDisc instFree hGeo in
/-- The original edge labels and the actual local boundary classes give
one consistent half-side labelling. In particular, a loop retains its
two distinct physical occurrences in the same genuine piece. -/
theorem exists_actual_placed_child_boundary_readout
    (tOrder : ∀ c : Fin E.components, Fin (k c) ≃ Ht[c])
    (ρ : ∀ c : Fin D.components, PieceRepresentation W₀ D st x.val c)
    (hq : ∀ c, (BorderedWP.markedImage (ρ c)).val.group.map (MulAut.conj (q c)).toMonoidHom =
      (Γ (I.vertexEquiv c)).val.group)
    (d : Fin r → Deck Λ) (hDistinct : Injective (fun e => referenceWordClass (d e)))
    (hOriginal : ∀ c (s : Hs[c]), pslConjugateOrInverse (d s.val.1)
      (Subgroup.inclusion (hSub (U c)) (src[ρ,hq;c,s])))
    (hTarget : ∀ c j, pslConjugateOrInverse (d (tOrder c j).val.1)
      (Subgroup.inclusion (hSub c) ((B c).axis j).deck)) :
    ∃ a : D.Isomorphism E, ∃ _ha : a.vertexEquiv = U,
      ∀ c (s : Hs[c]),
        ∃ j : Fin (k (U c)),
          (tOrder (U c) j).val = a.halfEdgeEquiv s.val ∧
          pslConjugateOrInverse (src[ρ,hq;c,s]) ((B (U c)).axis j).deck := by
  classical
  have hPos (c : Fin D.components) (s : Hs[c]) : 0 < D.boundaryLengths x.val c (ix[c,s]) := by
    unfold MulticurveCutData.boundaryLengths
    rw [Equiv.symm_apply_apply]
    exact x.property s.val.1
  have hExist (c : Fin D.components) (s : Hs[c]) :
      ∃ j, pslConjugateOrInverse (src[ρ,hq;c,s]) ((B (U c)).axis j).deck :=
    (exists_unique_placed_mixed_boundary_label (ρ c) (Γ (U c)) (q c) (hq c) (ell (U c))
      (B (U c)) (hGeo (U c)) (ix[c,s]) (hPos c s)).exists
  let j (c : Fin D.components) (s : Hs[c]) := (hExist c s).choose
  have hJ (c : Fin D.components) (s : Hs[c]) :
      pslConjugateOrInverse (src[ρ,hq;c,s]) ((B (U c)).axis (j c s)).deck := (hExist c s).choose_spec
  let y (c : Fin D.components) (s : Hs[c]) := tOrder (U c) (j c s)
  have hEdge (c : Fin D.components) (s : Hs[c]) : (y c s).val.1 = s.val.1 := by
    apply hDistinct
    apply (referenceWordClass_eq_iff _ _).mpr
    have hLocal := pslConjugate_inclusion (hSub (U c)) (hJ c s)
    have hOrig := pslConjugate_trans (hOriginal c s) hLocal
    exact pslConjugate_trans (hTarget (U c) (j c s)) (pslConjugate_symm hOrig)
  have hLocalInj (c : Fin D.components) : Injective (y c) := by
    intro s s' h
    have he := (tOrder (U c)).injective h
    have hJ' : pslConjugateOrInverse (src[ρ,hq;c,s']) ((B (U c)).axis (j c s)).deck := he ▸ hJ c s'
    have hSlot : ix[c,s] = ix[c,s'] :=
      placed_mixed_boundary_label_injective (ρ c) (Γ (U c)) (q c) (hq c) (B (U c)) (hJ c s) hJ'
    exact Sum.inr.inj ((Fintype.equivFin (D.Boundary c)).injective hSlot)
  have hTotalInj {c c' : Fin D.components} {s : Hs[c]} {s' : Hs[c']}
      (h : (y c s).val = (y c' s').val) : s.val = s'.val := by
    have hc : c = c' := (U).injective ((y c s).property.symm.trans
      ((congrArg E.edgeVertex h).trans (y c' s').property))
    subst c'
    exact congrArg Subtype.val (hLocalInj c (Subtype.ext h))
  let u (s : Fin r × Fin 2) := (y (D.edgeVertex s) ⟨s,rfl⟩).val
  have hSeparate (e : Fin r) : Injective (fun j => (u (e,j)).2) := by
    intro v w he
    let c := D.edgeVertex (e,v)
    let c' := D.edgeVertex (e,w)
    let p : Hs[c] := ⟨(e,v),rfl⟩
    let p' : Hs[c'] := ⟨(e,w),rfl⟩
    have hU : (y c p).val = (y c' p').val :=
      Prod.ext ((hEdge c p).trans (hEdge c' p').symm) he
    exact congrArg Prod.snd (hTotalInj (c := c) (c' := c') (s := p) (s' := p') hU)
  obtain ⟨a,ha,hA⟩ := MulticurveCutData.exists_isomorphism_of_actual_halfside_readout U I.genus_eq I.cusp_eq u
    (fun e j => hEdge (D.edgeVertex (e,j)) ⟨(e,j),rfl⟩) hSeparate
    (fun e j => (y (D.edgeVertex (e,j)) ⟨(e,j),rfl⟩).property.symm)
  refine ⟨a,ha,fun c s => ⟨j c s,?_,hJ c s⟩⟩
  have hShape (c : Fin D.components) (s : Hs[c]) : (y c s).val = u s.val := by
    obtain ⟨e,he⟩ := s
    subst c
    rfl
  exact (hShape c s).trans (hA s.val.1 s.val.2).symm

end WP.V5.GenuineChildCut
