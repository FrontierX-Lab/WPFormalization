import Papers.WP.Proof.Local.GenuineCutModuli.PieceCoordinateChange
import Papers.WP.Proof.Local.GenuineCutModuli.BoundaryRelabelComposition
import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuspLabelDescent

/-! A Borel invariant observable has the same value under any two actual
pointwise descriptions of the original child-cut family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {B₀ : SourceBundle A hc} (W₀ : ClassicalWPSource B₀)
  (S : ClassicalBorderedSlices W₀) {g n r : ℕ} (hg : Stable g n)
  (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local instance decoderDiscrete (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenSourceLift (A.model g n X).surface).group :=
  source_lift_discrete (A.model g n X).surface _
local instance decoderFree (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenSourceLift (A.model g n X).surface).group ℍ :=
  source_lift_free (A.model g n X).surface _

local notation "Actual" => ActualPoint A hc β D W
local notation "Family" => ∀ p : Actual, PieceTuple (G := G) D (actualLengths A hc β D W p).val

private theorem targetBoundaryIndex_eq_indexEquiv (p : Actual)
    (a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D W p) D)
    (c : Fin (actualDescriptor A hc β D W p).components)
    (i : (actualDescriptor A hc β D W p).Boundary c) :
    targetBoundaryIndex A hc β D W p a c i = a.boundaryIndexEquiv c (Fintype.equivFin _ i) := by
  let E := actualDescriptor A hc β D W p
  change Fintype.equivFin _ (boundaryMap E a c i) = Fintype.equivFin _
    (a.boundaryEquiv c ((Fintype.equivFin (E.Boundary c)).symm (Fintype.equivFin _ i)))
  rw [Equiv.symm_apply_apply]
  congr 1
  cases i <;> rfl

include hg in
/-- Two identified descriptions of one actual cut yield physically relabelled
child moduli points. -/
theorem physicalRelabel_of_identified_piece_points (p : Actual)
    (Y₀ Y₁ : PieceTuple (G := G) D (actualLengths A hc β D W p).val)
    (h₀ : ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D W p) D,
      ∀ c, ReindexedPieceIdentification A hc β D W W₀ S st p a c (Y₀ (a.vertexEquiv c)))
    (h₁ : ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D W p) D,
      ∀ c, ReindexedPieceIdentification A hc β D W W₀ S st p a c (Y₁ (a.vertexEquiv c))) :
    PhysicalRelabel W₀ S D st ⟨actualLengths A hc β D W p, Y₀⟩
      ⟨actualLengths A hc β D W p, Y₁⟩ := by
  classical
  obtain ⟨a, ha⟩ := h₀
  obtain ⟨b, hb⟩ := h₁
  let k := a.symm.trans b
  refine ⟨rfl, k, ?_⟩
  intro v
  obtain ⟨c, rfl⟩ := a.vertexEquiv.surjective v
  let B := A.model g n p.1
  let hComplete := hc g n p.1
  let l := chosenSourceLift B.surface
  let κ := nativeTuple B hComplete l p.2.val
  let hInjective := nativeTuple_injective B hComplete l p.2.val
  let hSimple := nativeTuple_simple B hComplete l p.2.val
  let hDisjoint := nativeTuple_disjoint B hComplete l p.2.val
  let E := actualDescriptor A hc β D W p
  let u : CutModuli (W0 := W₀) (D := D) S st := ⟨actualLengths A hc β D W p, Y₁⟩
  obtain ⟨ρ, C₀, hRep₀, _, hBound₀, hCusp₀⟩ := ha c
  obtain ⟨σ, C₁, hRep₁, _, hBound₁, hCusp₁⟩ := hb c
  let q := C₁.coordinate⁻¹ * C₀.coordinate
  have hv : k.vertexEquiv (a.vertexEquiv c) = b.vertexEquiv c := by
    change b.vertexEquiv (a.vertexEquiv.symm (a.vertexEquiv c)) = _
    rw [Equiv.symm_apply_apply]
  have hResult (v₁ : Fin D.components) (hv₁ : v₁ = b.vertexEquiv c)
      (read : Fin (D.boundaryCount (a.vertexEquiv c)) → Fin (D.boundaryCount v₁))
      (hRead : ∀ j : Fin (E.boundaryCount c),
        Fin.cast (congrArg D.boundaryCount hv₁) (read (a.boundaryIndexEquiv c j)) =
          b.boundaryIndexEquiv c j) :
      ∃ τ : PieceRepresentation W₀ D st u.1.val v₁,
        representedBy W₀ S D st u v₁ τ ∧
        (WP.V5.Local.BorderedWP.markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom =
          (WP.V5.Local.BorderedWP.markedImage τ).val.group ∧
        ∀ j : Fin (D.boundaryCount (a.vertexEquiv c)),
          WP.V5.DecoratedCutCandidate.PeripheralDeckConjugate
            (WP.V5.Local.BorderedWP.markedImage τ)
            (q * ρ.val.hom ((pieceReference W₀ D st (a.vertexEquiv c)).generator j) * q⁻¹)
            (τ.val.hom ((pieceReference W₀ D st v₁).generator (read j))) := by
    subst v₁
    refine ⟨σ, hRep₁, coreCoordinateChange_group C₀ C₁, ?_⟩
    intro j
    let j₀ := (a.boundaryIndexEquiv c).symm j
    let e : E.Boundary c := (Fintype.equivFin (E.Boundary c)).symm j₀
    have hIndex₀ : targetBoundaryIndex A hc β D W p a c e = j := by
      rw [targetBoundaryIndex_eq_indexEquiv]
      change a.boundaryIndexEquiv c (Fintype.equivFin _ ((Fintype.equivFin (E.Boundary c)).symm j₀)) = _
      rw [Equiv.apply_symm_apply, show j₀ = (a.boundaryIndexEquiv c).symm j from rfl,
        Equiv.apply_symm_apply]
    have hIndex₁ : targetBoundaryIndex A hc β D W p b c e = read j := by
      rw [targetBoundaryIndex_eq_indexEquiv]
      change b.boundaryIndexEquiv c (Fintype.equivFin _ ((Fintype.equivFin (E.Boundary c)).symm j₀)) = _
      rw [Equiv.apply_symm_apply]
      have hr := (hRead j₀).symm
      change b.boundaryIndexEquiv c j₀ = read (a.boundaryIndexEquiv c j₀) at hr
      rwa [show j₀ = (a.boundaryIndexEquiv c).symm j from rfl, Equiv.apply_symm_apply] at hr
    rw [← hIndex₁, ← hIndex₀]
    rcases he : e with ec | ee
    · let Cusp := cuspEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c
      obtain ⟨i, hi⟩ := Cusp.surjective ec
      have hCusp₀' := hCusp₀ (Cusp i)
      have hCusp₁' := hCusp₁ (Cusp i)
      have hSame₀ := nativePieceCusp_sameBoundary_of_ambient A hc W₀ hg D W β st p c a ρ C₀ i hCusp₀'
      have hSame₁ := nativePieceCusp_sameBoundary_of_ambient A hc W₀ hg D W β st p c b σ C₁ i hCusp₁'
      have hCompat := coreCoordinateChange_peripheral C₀ C₁ _ _ _ hSame₀ hSame₁
      let f₀ (j : {i : Fin n // E.cuspVertex i = c}) := ρ.val.hom
        ((pieceReference W₀ D st (a.vertexEquiv c)).generator
          (targetBoundaryIndex A hc β D W p a c (Sum.inl j)))
      let f₁ (j : {i : Fin n // E.cuspVertex i = c}) := σ.val.hom
        ((pieceReference W₀ D st (b.vertexEquiv c)).generator
          (targetBoundaryIndex A hc β D W p b c (Sum.inl j)))
      have hCompat' : WP.V5.DecoratedCutCandidate.PeripheralDeckConjugate
          (WP.V5.Local.BorderedWP.markedImage σ) (q * f₀ (Cusp i) * q⁻¹) (f₁ (Cusp i)) := hCompat
      change WP.V5.DecoratedCutCandidate.PeripheralDeckConjugate
        (WP.V5.Local.BorderedWP.markedImage σ) (q * f₀ ec * q⁻¹) (f₁ ec)
      rwa [hi] at hCompat'
    · let HalfSide := halfSideEquiv B hComplete l κ hInjective hSimple hDisjoint (β p.1) c
      obtain ⟨i, hi⟩ := HalfSide.surjective ee
      have hside : actualHalfSide A hc β D W p c i = ee := hi
      have hCompat := coreCoordinateChange_peripheral C₀ C₁ _ _ _
        (hBound₀ i).2 (hBound₁ i).2
      simpa only [hside] using hCompat
  obtain ⟨τ, hRep, hQ, hPeriph⟩ := hResult (k.vertexEquiv (a.vertexEquiv c)) hv
    (boundaryIndexRelabel D k (a.vertexEquiv c))
    (fun j => boundaryIndexRelabel_between_presentations a b c j)
  exact ⟨ρ, τ, q, hRep₀, hRep, hQ, hPeriph⟩

include hg in
/-- Any two pointwise identified families differ on each actual tuple only
by the original complete physical relabelling. -/
theorem decode_physicalRelabel_of_pointwise (F₀ F₁ : Family)
    (h₀ : PointwiseReindexedFamily A hc β D W W₀ S st F₀)
    (h₁ : PointwiseReindexedFamily A hc β D W W₀ S st F₁) (p : Actual) :
    PhysicalRelabel W₀ S D st (decode A hc β D W W₀ S st F₀ p)
      (decode A hc β D W W₀ S st F₁ p) := by
  exact physicalRelabel_of_identified_piece_points A hc W₀ S hg D W β st p
    (F₀ p) (F₁ p) (h₀ p) (h₁ p)

include hg in
/-- The original invariant tuple sum is independent of all choices in the
pointwise geometric cut description. -/
theorem trueShapeSum_eq_of_pointwise (F₀ F₁ : Family)
    (h₀ : PointwiseReindexedFamily A hc β D W W₀ S st F₀)
    (h₁ : PointwiseReindexedFamily A hc β D W W₀ S st F₁)
    (ψ : CutModuli (W0 := W₀) (D := D) S st → ℝ≥0∞)
    (hInv : InvariantObservable W₀ S D st ψ) :
    trueShapeSum A hc β D W W₀ S st F₀ ψ = trueShapeSum A hc β D W W₀ S st F₁ ψ := by
  classical
  funext X
  unfold trueShapeSum
  apply tsum_congr
  intro σ
  split_ifs with h
  · exact hInv _ _ (decode_physicalRelabel_of_pointwise A hc W₀ S hg D W β st F₀ F₁ h₀ h₁ ⟨X, σ, h⟩)
  · rfl

end WP.V5.GenuineChildCut
