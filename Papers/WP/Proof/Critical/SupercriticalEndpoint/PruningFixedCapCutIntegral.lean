import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapIntrinsicBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutNumericTest
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst

/-! The same intrinsic attachment weight on a physical labelled cut has
the original cusp-first cap integral and every exterior WP mass. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.TupleIntegral WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual
open WP.V5.ActualCutFibres WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

private theorem cap_direct_scalar_integral_reindex
    (S : ClassicalBorderedSlices W) (f : CoreGroup → ℝ≥0∞)
    (hf : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
    {g n k : ℕ} (st : Stable g n) (st' : Stable 0 k) (hg : g = 0)
    (U : Fin n → ℝ) (V : Fin k → ℝ) (hU : ∀ i, 0 ≤ U i) (hV : ∀ i, 0 ≤ V i)
    (e : Fin k ≃ Fin n) (he : U ∘ e = V) :
    (∫⁻ Y, sameGScalar (W.typeData g n st) (S.typeSource g n st) f hf U hU Y
      ∂G.wpMeasure g n U) =
    ∫⁻ Y, sameGScalar (W.typeData 0 k st') (S.typeSource 0 k st') f hf V hV Y
      ∂G.wpMeasure 0 k V := by
  subst g
  have hn : n = k := by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  subst n
  obtain ⟨E,hMP,hTransport⟩ :=
    WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W S 0 k st U hU e
  let T := W.typeData 0 k st
  let D := S.typeSource 0 k st
  let hUe : ∀ i, 0 ≤ (U ∘ e) i := fun i => hU (e i)
  let φ (L : Fin k → ℝ) (hL : ∀ i, 0 ≤ L i) := sameGScalar T D f hf L hL
  have hPoint (Y : G.Moduli 0 k U) : φ U hU Y = φ (U ∘ e) hUe (E Y) := by
    obtain ⟨X,rfl⟩ := (D.toOriginal U hU).surjective Y
    obtain ⟨Z,hZ⟩ := (D.toOriginal (U ∘ e) hUe).surjective (E (D.toOriginal U hU X))
    revert hZ
    refine Quot.inductionOn X ?_
    intro ρ
    refine Quot.inductionOn Z ?_
    intro τ hZ
    change D.toOriginal (U ∘ e) hUe (toModuli τ) =
      E (D.toOriginal U hU (toModuli ρ)) at hZ
    obtain ⟨q,hq⟩ := hTransport ρ τ hZ.symm
    change φ U hU (D.toOriginal U hU (toModuli ρ)) =
      φ (U ∘ e) hUe (E (D.toOriginal U hU (toModuli ρ)))
    rw [←hZ]
    dsimp only [φ]
    rw [sameGScalar_toOriginal T D f hf U hU (toModuli ρ),
      sameGScalar_toOriginal T D f hf (U ∘ e) hUe (toModuli τ)]
    exact hf (representedCoreGroup T.referencePeripheral U ρ)
      (representedCoreGroup T.referencePeripheral (U ∘ e) τ) q hq
  calc
    _ = ∫⁻ Y, φ (U ∘ e) hUe (E Y) ∂G.wpMeasure 0 k U := lintegral_congr hPoint
    _ = ∫⁻ Y, φ (U ∘ e) hUe Y ∂G.wpMeasure 0 k (U ∘ e) :=
      hMP.lintegral_comp_emb E.measurableEmbedding _
    _ = _ := by
      have hvec : (⟨U ∘ e,hUe⟩ : {L : Fin k → ℝ // ∀ i, 0 ≤ L i}) = ⟨V,hV⟩ :=
        Subtype.ext he
      exact congrArg (fun p : {L : Fin k → ℝ // ∀ i, 0 ≤ L i} =>
        ∫⁻ Y, φ p.val p.property Y ∂G.wpMeasure 0 k p.val) hvec

/-- Borel on the whole original cut family, invariant under physical
relabelling, and exactly the original cap weight times the exterior WP
mass at every fixed positive outer edge length. -/
theorem exists_original_fixed_cap_attachment_cut_product
    (N : ClassicalBorderedWPSource W M) (hCap : ClosedPlanarBoundaryCapping)
    {n : ℕ} (D : MulticurveCutData n 1)
    (st : ∀ c, Stable (D.genus c) (D.boundaryCount c)) (c : Fin D.components)
    (hPlanar : D.genus c = 0) (hUnique : ∀ j, D.genus j = D.genus c → j = c)
    (lab : Fin 1 ≃ CarrierSide D c) (hs : Stable 0 (cuspCount D c + 1)) (d : ℝ) :
    ∃ f : CoreGroup → ℝ≥0∞,
      ∃ hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
          f Γ = f Δ,
        let Ψ := cutIntrinsicNumericTest W N.slices D st f hfConj c
        Measurable Ψ ∧ InvariantObservable W N.slices D st Ψ ∧
        (∀ (L : ℝ) (hL : 0 < L)
          (ρ : MarkedRepresentation (W.typeData 0 (cuspCount D c + 1) hs).referencePeripheral
            (carrierBoundaryLengths (cuspCount D c) (fun _ : Fin 1 => L))),
          f (representedCoreGroup _ _ ρ) =
            nativeFixedCapAttachmentMajorant M (cuspCount D c) hs L hL d
              (nativeSourcePoint N.slices 0 (cuspCount D c) 1 hs (fun _ => L) (fun _ => hL) ρ)) ∧
        ∀ x : PositiveLengths 1,
          let k := cuspCount D c
          let L := x.val 0
          (∫⁻ Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) =
            (∏ j ∈ Finset.univ.erase c,
              G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j) univ) *
            ∫⁻ Y, nativeFixedCapAttachmentMajorant M k hs L (x.property 0) d Y
              ∂G.wpMeasure 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L)) := by
  let k := cuspCount D c
  obtain ⟨f₀,hf₀,hFrame,hRead⟩ := exists_original_fixed_cap_attachment_intrinsic_borel N hCap k hs d
  let f : CoreGroup → ℝ≥0∞ := f₀ ∘ Subtype.val
  have hf : Measurable f := hf₀.comp measurable_subtype_coe
  have hfConj (Γ Δ : CoreGroup) (q : PSL2)
      (h : Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group) : f Γ = f Δ := by
    have hEq : Δ.val = reframedSurface Γ.val q⁻¹ := by
      have hr := WP.V5.Local.AreaRootedClasses.reframed_group_map Γ.val q⁻¹
      rw [inv_inv] at hr
      apply Subtype.ext
      exact states_eq_of_groups_eq _ _ (h.symm.trans hr)
    change f₀ Γ.val = f₀ Δ.val
    rw [hEq,hFrame]
  refine ⟨f,hfConj,measurable_cutIntrinsicNumericTest W N.slices D st _ _ hf c,
    cutIntrinsicNumericTest_invariant W N.slices D st _ _ c hUnique,hRead,?_⟩
  intro x
  let U := cutLengthFace D x c
  let L := x.val 0
  let hL := x.property 0
  let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
  let hV := carrier_lengths_nonnegative k (fun _ : Fin 1 => L) (fun _ => hL)
  let e := cuspFirstOrdering D c lab
  have he : U.val ∘ e = V := by
    change D.boundaryLengths x.val c ∘ e = _
    rw [boundary_lengths_cusp_first D c lab x.val]
    exact congrArg (carrierBoundaryLengths k) (funext fun i =>
      congrArg x.val (Subsingleton.elim (edgeOf D c lab i) 0))
  rw [cutIntrinsicNumericTest_lintegral_pieceWP W N.slices D st f hfConj hf c x]
  apply congrArg (_ * ·)
  rw [cap_direct_scalar_integral_reindex N.slices f hfConj (st c) hs hPlanar U.val V U.nonnegative hV e he]
  apply lintegral_congr
  intro Y
  let T := W.typeData 0 (k+1) hs
  let E := (N.slices.typeSource 0 (k+1) hs).toOriginal V hV
  obtain ⟨X,rfl⟩ := E.surjective Y
  induction X using Quot.inductionOn with
  | h ρ =>
    change sameGScalar T (N.slices.typeSource 0 (k+1) hs) f hfConj V hV (E (toModuli ρ)) = _
    rw [sameGScalar_toOriginal]
    exact hRead L hL ρ

end WP.V5.Stage1.PruningAttachment
