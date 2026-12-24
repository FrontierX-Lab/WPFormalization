import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapLengthTest
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentOriginal
import Papers.WP.Proof.External.GenuineMarkedLengthCut

/-! Uniform Q.7 attachment control with every finite nonnegative
Borel test of the same inherited outer waist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.ActualCutFibres
open WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.BoundedCarrierCount
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

theorem original_fixed_cap_attachment_cut_weighted_count_mean_le_uniform
    (N : ClassicalBorderedWPSource W M)
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ}
      (D : MulticurveCutData n 1) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
      (c : Fin D.components) (hPlanar : D.genus c = 0)
      (hUnique : ∀ j, D.genus j = D.genus c → j = c)
      (lab : Fin 1 ≃ CarrierSide D c) (hk : 2 ≤ cuspCount D c)
      (hs : Stable 0 (cuspCount D c + 1)) (d : ℝ), d ≤ 1 →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
        (hg : Stable g n) (hβ : SourceLabelsAgree A hc β W hg),
        (g,n) ≠ (1,1) → (g,n) ≠ (2,0) →
        D.ConnectedWithin Finset.univ → (∑ j, D.genus j) + 1 + 1 = g + D.components →
    ∃ (f : CoreGroup → ℝ≥0∞)
      (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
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
      ∀ (φ : ℝ → ℝ≥0∞), Measurable φ → (∀ L, φ L ≠ ⊤) →
        let weighted (t : CutModuli (W0 := W) (D := D) N.slices st) := φ (t.1.val 0) * Ψ t
        Measurable (trueShapeSum A hc β D d W N.slices st F weighted) ∧
        (∫⁻ X, trueShapeSum A hc β D d W N.slices st F weighted X ∂wpProbability G g n) ≤
          ENNReal.ofReal (C*d) * ∫⁻ X, trueShapeLengthSum A hc β D d (fun x => φ (x 0)) X
            ∂wpProbability G g n := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_positive_cap_attachment_majorant_mean_le N I hCap
  refine ⟨C,hC,?_⟩
  intro g n D st c hPlanar hUnique lab hk hs d hd β hg hβ h11 h20 hConn hEuler
  obtain ⟨f,hfConj,F,hF,hRead,hOuter⟩ :=
    original_fixed_cap_attachment_outer_test_disintegration N hCap D st c hPlanar hUnique lab hs d
      β hg hβ h11 h20 hConn hEuler
  refine ⟨f,hfConj,F,hF,hRead,?_⟩
  intro φ hφ hFinite weighted
  obtain ⟨hMeas,hEq⟩ := hOuter φ hφ hFinite
  refine ⟨hMeas,?_⟩
  have hφ' : Measurable (fun x : Fin 1 → ℝ => φ (x 0)) := hφ.comp (measurable_pi_apply 0)
  obtain ⟨_,hCount⟩ := TrueCutClassical.genuine_marked_length_cut A hc W N.slices β hg
    hβ h11 h20 1 D st hConn hEuler d (fun x => φ (x 0)) hφ'
  simp only [wpProbability,lintegral_smul_measure,smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal (C*d))]
  refine mul_le_mul' le_rfl ?_
  change (∫⁻ X, trueShapeSum A hc β D d W N.slices st F weighted X
      ∂G.wpMeasure g n (fun _ => 0)) ≤ _
  rw [hEq,hCount,mul_left_comm (ENNReal.ofReal (C*d)) ((D.orientationStabilizerIndex : ℝ≥0∞)⁻¹)]
  refine mul_le_mul' le_rfl ?_
  rw [←positive_length_box_lintegral_eq 1 d
    (fun x => φ (x 0) * ENNReal.ofReal (D.volumeProduct G x) * ∏ e, ENNReal.ofReal (x e)),
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  have hCut : MeasurableSet {x : PositiveLengths 1 | ∀ e, x.val e ≤ d} := by
    have hSet : {x : PositiveLengths 1 | ∀ e, x.val e ≤ d} =
        (fun x : PositiveLengths 1 => x.val 0) ⁻¹' Iic d := by
      ext x
      simp only [mem_setOf_eq,mem_preimage,mem_Iic]
      exact ⟨fun h => h 0,fun h e => by rwa [Fin.eq_zero e]⟩
    rw [hSet]
    exact measurableSet_Iic.preimage ((measurable_pi_apply 0).comp measurable_subtype_coe)
  filter_upwards [ae_restrict_mem hCut] with x hx
  let k := cuspCount D c
  let L := x.val 0
  let hL := x.property 0
  let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
  let μ := G.wpMeasure 0 (k+1) V
  let w := nativeFixedCapAttachmentMajorant M k hs L hL d
  let cap := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
  let ν (j : Fin D.components) :=
    G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j)
  have hMass : μ univ = cap univ := by
    let U := D.boundaryLengths x.val c
    let e := cuspFirstOrdering D c lab
    have he : U ∘ e = V := by
      change D.boundaryLengths x.val c ∘ _ = _
      rw [boundary_lengths_cusp_first D c lab x.val]
      exact congrArg (carrierBoundaryLengths k) (funext fun i =>
        congrArg x.val (Subsingleton.elim (edgeOf D c lab i) 0))
    let mass (g n : ℕ) (u : Fin n → ℝ) := G.wpMeasure g n u univ
    have hMP {p q : ℕ} (s : Stable 0 p) (u : Fin p → ℝ) (hu : ∀ j, 0 ≤ u j)
        (v : Fin q → ℝ) (e : Fin q ≃ Fin p) (he : u ∘ e = v) : mass 0 p u = mass 0 q v := by
      have hqp : q = p := by simpa only [Fintype.card_fin] using Fintype.card_congr e
      subst q
      subst v
      obtain ⟨E,hMeasure,_⟩ :=
        WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W N.slices 0 p s u hu e
      have h := hMeasure.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
      simpa only [preimage_univ] using h
    have h0 : Stable 0 (D.boundaryCount c) := hPlanar ▸ st c
    have h := hMP h0 U (cutLengthFace D x c).nonnegative V e he
    change mass 0 (k+1) V = mass (D.genus c) (D.boundaryCount c) U
    rw [hPlanar]
    exact h.symm
  have hNorm := (hBound k hk hs L hL d (hx 0) hd).2
  have hFin : μ univ ≠ ⊤ := G.finite_volume 0 (k+1) V hs
    (carrier_lengths_nonnegative k _ (fun _ => hL))
  have hPos : μ univ ≠ 0 := by
    intro hz
    have hp := fixed_cap_parent_volume_positive G k hs L hL.le
    change 0 < (μ univ).toReal at hp
    rw [hz,ENNReal.toReal_zero] at hp
    exact (lt_irrefl 0) hp
  have hUnnorm : (∫⁻ Y, w Y ∂μ) ≤ μ univ * ENNReal.ofReal (C*d) := by
    change (∫⁻ Y, w Y ∂(μ univ)⁻¹ • μ) ≤ _ at hNorm
    rw [lintegral_smul_measure,smul_eq_mul] at hNorm
    calc
      _ = μ univ * ((μ univ)⁻¹ * ∫⁻ Y, w Y ∂μ) := by
        rw [←mul_assoc,ENNReal.mul_inv_cancel hPos hFin,one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hNorm
  have hMassProduct : (∏ j ∈ Finset.univ.erase c, ν j univ) * μ univ =
      ∏ j, ν j univ := by
    rw [hMass, mul_comm]
    exact Finset.mul_prod_erase Finset.univ (fun j => ν j univ) (Finset.mem_univ c)
  have hVolume : (∏ j, ν j univ) = ENNReal.ofReal (D.volumeProduct G x.val) := by
    unfold MulticurveCutData.volumeProduct wpVolume
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl (fun j _ =>
      (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st j) (cutLengthFace D x j).nonnegative)).symm)
  have hRaw :
    (((∏ j ∈ Finset.univ.erase c, ν j univ) * ∫⁻ Y, w Y ∂μ) *
      ∏ e, ENNReal.ofReal (x.val e)) ≤
      ENNReal.ofReal (C*d) * (ENNReal.ofReal (D.volumeProduct G x.val) * ∏ e, ENNReal.ofReal (x.val e)) := by
    calc
      _ ≤ ((∏ j ∈ Finset.univ.erase c, ν j univ) * (μ univ * ENNReal.ofReal (C*d))) *
          ∏ e, ENNReal.ofReal (x.val e) := mul_le_mul' (mul_le_mul' le_rfl hUnnorm) le_rfl
      _ = ENNReal.ofReal (C*d) * (((∏ j ∈ Finset.univ.erase c, ν j univ) * μ univ) *
          ∏ e, ENNReal.ofReal (x.val e)) := by ac_rfl
      _ = _ := by rw [hMassProduct,hVolume]
  refine (mul_le_mul' (show φ L ≤ φ L from le_rfl) hRaw).trans_eq ?_
  change φ L * (ENNReal.ofReal (C*d) * (ENNReal.ofReal (D.volumeProduct G x.val) *
    ∏ e, ENNReal.ofReal (x.val e))) = _
  ac_rfl

end WP.V5.Stage1.PruningAttachment
