import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapCutIntegral
import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer

/-! The genuine marked Q.7 cut law with a Borel test of the physical
outer waist. The test stays inside the same original WP integral. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

theorem original_fixed_cap_attachment_outer_test_disintegration
    (N : ClassicalBorderedWPSource W M) (hCap : ClosedPlanarBoundaryCapping) {g n : ℕ}
    (D : MulticurveCutData n 1) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (c : Fin D.components) (hPlanar : D.genus c = 0)
    (hUnique : ∀ j, D.genus j = D.genus c → j = c)
    (lab : Fin 1 ≃ CarrierSide D c) (hs : Stable 0 (cuspCount D c + 1)) (d : ℝ)
    (β : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hg : Stable g n) (hβ : SourceLabelsAgree A hc β W hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ j, D.genus j) + 1 + 1 = g + D.components) :
    ∃ (f : CoreGroup → ℝ≥0∞)
      (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
        f Γ = f Δ)
      (F : ∀ p : ActualPoint A hc β D d, PieceTuple (G := G) D (actualLengths A hc β D d p).val),
      let k := cuspCount D c
      let Ψ := cutIntrinsicNumericTest W N.slices D st f hfConj c
      PointwiseReindexedFamily A hc β D d W N.slices st F ∧
      (∀ (L : ℝ) (hL : 0 < L)
        (ρ : MarkedRepresentation (W.typeData 0 (k+1) hs).referencePeripheral
          (carrierBoundaryLengths k (fun _ : Fin 1 => L))),
        f (representedCoreGroup _ _ ρ) =
          nativeFixedCapAttachmentMajorant M k hs L hL d
            (nativeSourcePoint N.slices 0 k 1 hs (fun _ => L) (fun _ => hL) ρ)) ∧
      ∀ (φ : ℝ → ℝ≥0∞), Measurable φ → (∀ x, φ x ≠ ⊤) →
        let weighted (t : CutModuli (W0 := W) (D := D) N.slices st) := φ (t.1.val 0) * Ψ t
        Measurable (trueShapeSum A hc β D d W N.slices st F weighted) ∧
        (∫⁻ X, trueShapeSum A hc β D d W N.slices st F weighted X ∂G.wpMeasure g n (fun _ => 0)) =
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻ x : PositiveLengths 1 in {x | ∀ e, x.val e ≤ d},
              let L := x.val 0
              let μ := G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L))
              φ L * (((∏ j ∈ Finset.univ.erase c,
                G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j) univ) *
                (∫⁻ Y, nativeFixedCapAttachmentMajorant M k hs L (x.property 0) d Y ∂μ)) *
                ∏ e, ENNReal.ofReal (x.val e)) ∂positiveLengthMeasure := by
  obtain ⟨f,hfConj,hMeas,hInv,hRead,hProduct⟩ :=
    exists_original_fixed_cap_attachment_cut_product N hCap D st c hPlanar hUnique lab hs d
  obtain ⟨F,hF,hIntegral⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hc W N.slices D d β st hg hβ h11 h20 hConn hEuler
  refine ⟨f,hfConj,F,hF,hRead,?_⟩
  intro φ hφ hFinite weighted
  let Ψ := cutIntrinsicNumericTest W N.slices D st f hfConj c
  have hLength : Measurable (fun t : CutModuli (W0 := W) (D := D) N.slices st => t.1.val 0) :=
    (measurable_pi_apply 0).comp (measurable_fst.comp (comap_measurable (cutModuliToTotal W N.slices D st)))
  have hM : Measurable weighted := (hφ.comp hLength).mul hMeas
  have hW : InvariantObservable W N.slices D st weighted := by
    intro t u h
    change φ (t.1.val 0) * Ψ t = φ (u.1.val 0) * Ψ u
    exact congrArg₂ (· * ·) (congrArg (fun x : Fin 1 → ℝ => φ (x 0)) h.1) (hInv t u h)
  obtain ⟨hSum,_,hEq⟩ := hIntegral weighted hM hW
  refine ⟨hSum,hEq.trans ?_⟩
  apply congrArg ((D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ * ·)
  apply lintegral_congr
  intro x
  change ((∫⁻ Y : PieceTuple (G := G) D x.val, φ (x.val 0) * Ψ ⟨x,Y⟩
    ∂pieceWP (G := G) D x.val) * ∏ e, ENNReal.ofReal (x.val e)) = _
  rw [lintegral_const_mul' _ _ (hFinite (x.val 0)),hProduct x,mul_assoc]

end WP.V5.Stage1.PruningAttachment
