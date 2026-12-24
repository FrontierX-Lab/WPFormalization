import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeSaturation
import Papers.WP.Proof.Local.GenuineCutSupport.Represented
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickeLengthFibre
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameWaist

/-! The off-screen test on the original labelled cut incidence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane Classical BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity WP.V5.GenuineChildCut
open WP.V5.Local.AreaRootedClasses WP.External.ShortFillingGeometry
open WP.V5.Local.WindowGroup WP.V5.Stage1.CoherentLift WP.V5.Local.TupleIntegral WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps

variable {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))

/-- Off-screen complement on the actual holonomy group. -/
def offIntrinsicFrickeScreen
    (Γ : {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}) :
    ℝ≥0∞ :=
  if groupInIntrinsicFrickeScreen R Z σ Γ.val then 0 else 1

theorem offIntrinsicFrickeScreen_conjugate
    (Γ Δ : {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty})
    (q : PSL2)
    (h : Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group) :
    offIntrinsicFrickeScreen R σ Γ = offIntrinsicFrickeScreen R σ Δ := by
  have hDeck : IsometricDeckConjugacy Γ.val Δ.val (pslToIsometryHom q) := by
    change (Γ.val.val.group.map pslToIsometryHom).map
      (MulAut.conj (pslToIsometryHom q)).toMonoidHom = Δ.val.val.group.map pslToIsometryHom
    rw [←h,Subgroup.map_map,Subgroup.map_map]
    congr 1
    apply MonoidHom.ext
    intro a
    change pslToIsometryHom q * pslToIsometryHom a * (pslToIsometryHom q)⁻¹ =
      pslToIsometryHom (q * a * q⁻¹)
    simp only [map_mul,map_inv]
  simp only [offIntrinsicFrickeScreen,
    groupInIntrinsicFrickeScreen_isometric_iff R Z σ Γ.val Δ.val (pslToIsometryHom q) hDeck]

theorem measurable_offIntrinsicFrickeScreen {m : ℕ}
    (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) :
    Measurable (offIntrinsicFrickeScreen R σ) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_groupInIntrinsicFrickeScreen R Z σ b hb hσ).preimage
    measurable_subtype_coe

/-- This test reads the literal deck group of the original cut piece.
It is invariant under its physical choice of coordinate frame. -/
def physicalOffIntrinsicFrickeScreen (T : QuotientSurface.{w}) : ℝ≥0∞ :=
  if ∃ (Γ : SurfaceGroup) (E : DeckIsometry),
      (Γ.val.group.map pslToIsometryHom).map (MulAut.conj E).toMonoidHom = T.Γ ∧
        groupInFrickeScreen R Z σ Γ then 0 else 1

theorem physicalOffIntrinsicFrickeScreen_of_coreCoordinate
    {T : QuotientSurface.{w}} (Γ : {Γ : SurfaceGroup //
      (interior (CoreCover.coreDomain Γ.val.group)).Nonempty})
    (C : CoreCoordinateRealization T Γ.val) :
    physicalOffIntrinsicFrickeScreen R σ T = offIntrinsicFrickeScreen R σ Γ := by
  let Δ := reframedSurface Γ.val C.coordinate⁻¹
  have hΔ := reframed_group_map Γ.val C.coordinate⁻¹
  rw [inv_inv] at hΔ
  have hDeck : Δ.val.group.map pslToIsometryHom = T.Γ := by
    rw [C.group_eq]
    exact congrArg (fun K : Subgroup PSL2 => K.map pslToIsometryHom) hΔ.symm
  have hInv := groupInIntrinsicFrickeScreen_isometric_iff R Z σ Δ Γ.val
    (pslToIsometryHom C.coordinate⁻¹)
    (reframe_back_deck_conjugacy Γ.val C.coordinate⁻¹)
  have hGroup : (∃ (Λ : SurfaceGroup) (E : DeckIsometry),
      (Λ.val.group.map pslToIsometryHom).map (MulAut.conj E).toMonoidHom = T.Γ ∧
        groupInFrickeScreen R Z σ Λ) ↔ groupInIntrinsicFrickeScreen R Z σ Δ := by
    rw [groupInIntrinsicFrickeScreen_iff_deck_orbit]
    constructor
    · rintro ⟨Λ,E,hE,hΛ⟩
      have he : IsometricDeckConjugacy Λ Δ E := hE.trans hDeck.symm
      exact ⟨Λ,E⁻¹,isometricDeckConjugacy_symm he,hΛ⟩
    · rintro ⟨Λ,E,hE,hΛ⟩
      have he := isometricDeckConjugacy_symm hE
      exact ⟨Λ,E⁻¹,he.trans hDeck,hΛ⟩
  simp only [physicalOffIntrinsicFrickeScreen,offIntrinsicFrickeScreen,hGroup,hInv]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The off-screen test on the actual cut component, evaluated on its
unmarked original varying-length holonomy class. -/
def cutOffIntrinsicFrickeScreen (c : Fin D.components)
    (t : CutModuli (W0:=W0) (D:=D) S st) : ℝ≥0∞ :=
  totalModuliScalar (pieceReference W0 D st c)
    (offIntrinsicFrickeScreen R σ) (offIntrinsicFrickeScreen_conjugate R σ)
    (zeroSlots D c) ((cutModuliToTotal W0 S D st t).2 c)

theorem measurable_cutOffIntrinsicFrickeScreen {m : ℕ}
    (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (c : Fin D.components) :
    Measurable (cutOffIntrinsicFrickeScreen R σ W0 S D st c) := by
  have hm : Measurable (fun t : CutModuli (W0:=W0) (D:=D) S st =>
      (cutModuliToTotal W0 S D st t).2 c) :=
    (measurable_pi_apply c).comp (measurable_snd.comp
      (comap_measurable (cutModuliToTotal W0 S D st)))
  exact (totalScalar_measurable_of_quotient_borel (pieceReference W0 D st c)
    (offIntrinsicFrickeScreen R σ) (offIntrinsicFrickeScreen_conjugate R σ)
    (measurable_offIntrinsicFrickeScreen R σ b hb hσ) (zeroSlots D c)
    (totalQuotientBorel_of_classical _ _)).comp hm

theorem cutOffIntrinsicFrickeScreen_of_representedBy (c : Fin D.components)
    (t : CutModuli (W0:=W0) (D:=D) S st)
    (ρ : PieceRepresentation W0 D st t.1.val c)
    (hρ : representedBy W0 S D st t c ρ) :
    cutOffIntrinsicFrickeScreen R σ W0 S D st c t =
      offIntrinsicFrickeScreen R σ
        (representedCoreGroup (pieceReference W0 D st c) (D.boundaryLengths t.1.val c) ρ) := by
  unfold cutOffIntrinsicFrickeScreen cutModuliToTotal
  rw [totalModuliScalar_moduliSlice]
  change (S.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D t.1 c).nonnegative (toModuli ρ) = t.2 c at hρ
  rw [←hρ]
  simp only [MeasurableEquiv.symm_apply_apply,moduliScalar_toModuli]
  rfl

/-- The distinguished unique component is fixed by each permissible
descriptor relabelling. Its original Fricke complement is invariant. -/
theorem cutOffIntrinsicFrickeScreen_invariant (c : Fin D.components)
    (hc : ∀ d, D.genus d = D.genus c → d = c) :
    InvariantObservable W0 S D st (cutOffIntrinsicFrickeScreen R σ W0 S D st c) := by
  intro t u htu
  obtain ⟨_hx,a,ha⟩ := htu
  have he : a.vertexEquiv c = c := hc _ (a.genus_eq c)
  obtain ⟨ρ,τ,q,hρ,hτ,hq,_⟩ := ha c
  calc
    _ = offIntrinsicFrickeScreen R σ
        (representedCoreGroup (pieceReference W0 D st c) (D.boundaryLengths t.1.val c) ρ) :=
      cutOffIntrinsicFrickeScreen_of_representedBy R σ W0 S D st c t ρ hρ
    _ = offIntrinsicFrickeScreen R σ
        (representedCoreGroup (pieceReference W0 D st (a.vertexEquiv c))
          (D.boundaryLengths u.1.val (a.vertexEquiv c)) τ) :=
      offIntrinsicFrickeScreen_conjugate R σ _ _ q hq
    _ = cutOffIntrinsicFrickeScreen R σ W0 S D st (a.vertexEquiv c) u :=
      (cutOffIntrinsicFrickeScreen_of_representedBy R σ W0 S D st _ u τ hτ).symm
    _ = cutOffIntrinsicFrickeScreen R σ W0 S D st c u :=
      congrArg (fun d => cutOffIntrinsicFrickeScreen R σ W0 S D st d u) he

/-- The physical child WP product keeps every exterior mass exactly once.
The off-screen scalar is evaluated on the distinguished original cap only. -/
theorem cutOffIntrinsicFrickeScreen_lintegral_pieceWP {m : ℕ}
    (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (c : Fin D.components) (x : PositiveLengths r) :
    let L := cutLengthFace D x c
    (∫⁻ Y : PieceTuple (G:=G) D x.val,
      cutOffIntrinsicFrickeScreen R σ W0 S D st c ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) =
      (∏ j ∈ Finset.univ.erase c,
        G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j) univ) *
      ∫⁻ Y, sameGScalar (W0.typeData _ _ (st c)) (S.typeSource _ _ (st c))
        (offIntrinsicFrickeScreen R σ) (offIntrinsicFrickeScreen_conjugate R σ)
        L.val L.nonnegative Y ∂G.wpMeasure (D.genus c) (D.boundaryCount c) L.val := by
  let L := cutLengthFace D x c
  let ref := pieceReference W0 D st c
  let p := S.typeSource (D.genus c) (D.boundaryCount c) (st c)
  let φ := sameGScalar (W0.typeData _ _ (st c)) p
    (offIntrinsicFrickeScreen R σ) (offIntrinsicFrickeScreen_conjugate R σ) L.val L.nonnegative
  let μ (j : Fin D.components) :=
    G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j)
  have hφ : Measurable φ := by
    have hTotal := totalScalar_measurable_of_quotient_borel ref
      (offIntrinsicFrickeScreen R σ) (offIntrinsicFrickeScreen_conjugate R σ)
      (measurable_offIntrinsicFrickeScreen R σ b hb hσ) (zeroSlots D c)
      (totalQuotientBorel_of_classical _ _)
    have hS := (hTotal.comp (measurable_moduliSlice ref L)).comp
      (p.toOriginal L.val L.nonnegative).symm.measurable
    simpa only [φ,sameGScalar,Function.comp_def,totalModuliScalar_moduliSlice] using hS
  let (j : Fin D.components) : IsFiniteMeasure (μ j) :=
    ⟨(G.finite_volume _ _ _ (st j) (cutLengthFace D x j).nonnegative).lt_top⟩
  have hObs (Y : PieceTuple (G:=G) D x.val) :
      cutOffIntrinsicFrickeScreen R σ W0 S D st c ⟨x,Y⟩ = φ (Y c) :=
    totalModuliScalar_moduliSlice ref (offIntrinsicFrickeScreen R σ)
      (offIntrinsicFrickeScreen_conjugate R σ) L _
  change (∫⁻ Y : PieceTuple (G:=G) D x.val,
      cutOffIntrinsicFrickeScreen R σ W0 S D st c ⟨x,Y⟩ ∂Measure.pi μ) =
    (∏ j ∈ Finset.univ.erase c, μ j univ) * ∫⁻ Y, φ Y ∂μ c
  rw [lintegral_congr hObs, ← lintegral_map hφ (measurable_pi_apply c),
    Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul]
  rfl

section OriginalWindow

variable (hcA : CompleteAmbient A) {g : ℕ} (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- The original cut family computes the screen on the physical piece
whose original descriptor vertex maps to the specified cap vertex. -/
theorem cutOffIntrinsicFrickeScreen_decode
    (F : ∀ p : ActualPoint A hcA β D W,
      PieceTuple (G:=G) D (actualLengths A hcA β D W p).val)
    (hF : PointwiseReindexedFamily A hcA β D W W0 S st F)
    (c : Fin D.components) (p : ActualPoint A hcA β D W) :
    ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D,
      cutOffIntrinsicFrickeScreen R σ W0 S D st c
        (decode A hcA β D W W0 S st F p) =
      physicalOffIntrinsicFrickeScreen R σ
        (actualPiece A hcA β D W p (a.vertexEquiv.symm c)).model.surface := by
  obtain ⟨a,ha⟩ := hF p
  refine ⟨a, ?_⟩
  let d := a.vertexEquiv.symm c
  have hd : a.vertexEquiv d = c := a.vertexEquiv.apply_symm_apply c
  obtain ⟨ρ,C,hρ,_⟩ := ha d
  let t := decode A hcA β D W W0 S st F p
  have ht : representedBy W0 S D st t (a.vertexEquiv d) ρ := hρ
  calc
    _ = cutOffIntrinsicFrickeScreen R σ W0 S D st (a.vertexEquiv d) t :=
      congrArg (fun v => cutOffIntrinsicFrickeScreen R σ W0 S D st v t) hd.symm
    _ = offIntrinsicFrickeScreen R σ
        (representedCoreGroup (pieceReference W0 D st (a.vertexEquiv d))
          (D.boundaryLengths t.1.val (a.vertexEquiv d)) ρ) :=
      cutOffIntrinsicFrickeScreen_of_representedBy R σ W0 S D st _ t ρ ht
    _ = _ := (physicalOffIntrinsicFrickeScreen_of_coreCoordinate R σ _ C).symm

/-- Exact original WP cut integral for the intrinsic off-screen test.
Contracting the cap vertex choice under its actual relabellings makes
this a valid test of the raw original count. -/
theorem actual_cutOffIntrinsicFrickeScreen_disintegration {m : ℕ}
    (b : Fin m → Deck Q.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (c : Fin D.components)
    (hc : ∀ d, D.genus d = D.genus c → d = c)
    (hg : WP.Stable g n) (hβ : SourceLabelsAgree A hcA β W0 hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ d, D.genus d) + r + 1 = g + D.components) :
    ∃ F : ∀ p : ActualPoint A hcA β D W,
      PieceTuple (G:=G) D (actualLengths A hcA β D W p).val,
      (∀ p : ActualPoint A hcA β D W,
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D,
          cutOffIntrinsicFrickeScreen R σ W0 S D st c
            (decode A hcA β D W W0 S st F p) =
          physicalOffIntrinsicFrickeScreen R σ
            (actualPiece A hcA β D W p (a.vertexEquiv.symm c)).model.surface) ∧
      Measurable (trueShapeSum A hcA β D W W0 S st F
        (cutOffIntrinsicFrickeScreen R σ W0 S D st c)) ∧
      (∫⁻ X, trueShapeSum A hcA β D W W0 S st F
        (cutOffIntrinsicFrickeScreen R σ W0 S D st c) X
        ∂G.wpMeasure g n (fun _ => 0)) =
        (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
          ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
            (∫⁻ Y : PieceTuple (G:=G) D x.val,
              cutOffIntrinsicFrickeScreen R σ W0 S D st c ⟨x,Y⟩ ∂pieceWP (G:=G) D x.val) *
              ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F,hF,hIntegral⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration
    A hcA W0 S D W β st hg hβ h11 h20 hConn hEuler
  obtain ⟨hMeas,_,hEq⟩ := hIntegral _
    (measurable_cutOffIntrinsicFrickeScreen R σ W0 S D st b hb hσ c)
    (cutOffIntrinsicFrickeScreen_invariant R σ W0 S D st c hc)
  exact ⟨F,cutOffIntrinsicFrickeScreen_decode R σ W0 S D st hcA W β F hF c,hMeas,hEq⟩

end OriginalWindow

section CapFibre

open WP.V5.Local.ConformalWitness.FiniteCuspCap

variable (a : ℕ) (hStable : WP.Stable 0 (a+1))
  (J : JointBorderedTypeSource (S.typeSource 0 (a+1) hStable) (oneWaistFace a))
  (σ₀ : Set (TotalModuli (W0.typeData 0 (a+1) hStable).referencePeripheral (oneWaistFace a)))

local notation "R₀" => ClassicalWPTypeSource.referencePeripheral (W0.typeData 0 (a+1) hStable)
local notation "D₀" => (S.typeSource 0 (a+1) hStable)
local notation "off" => (offIntrinsicFrickeScreen R₀ σ₀)
local notation "conjOff" => (offIntrinsicFrickeScreen_conjugate R₀ σ₀)

private theorem capFibre_off_le_indicator (L : LengthFace (a+1) (oneWaistFace a))
    (Y : BorderedWP.Moduli R₀ L.val) :
    moduliScalar R₀ off conjOff L.val Y ≤
      (σ₀ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (moduliSlice R₀ L Y) := by
  induction Y using Quot.inductionOn with
  | h ρ =>
    let X : TotalRepresentation R₀ (oneWaistFace a) :=
      ⟨⟨L,ρ.val⟩,ρ.property⟩
    change off (representedCoreGroup R₀ L.val ρ) ≤
      (σ₀ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (Quot.mk _ X)
    by_cases h : (Quot.mk _ X : TotalModuli R₀ (oneWaistFace a)) ∈ σ₀
    · have hs : groupInIntrinsicFrickeScreen R₀ (oneWaistFace a) σ₀
          (representedCoreGroup R₀ L.val ρ).val :=
        Or.inl ⟨X,h,rfl⟩
      rw [indicator_of_notMem (show Quot.mk _ X ∉ σ₀ᶜ from not_not_intro h)]
      simp [offIntrinsicFrickeScreen,hs]
    · rw [indicator_of_mem (show Quot.mk _ X ∈ σ₀ᶜ from h)]
      unfold offIntrinsicFrickeScreen
      split_ifs <;> simp

/-- Reordering the genuine cap slots preserves its intrinsic complement
integral. In cusp-first order the integral is bounded by the complement
mass of the very same original mixed WP kernel. -/
theorem actual_capFibre_off_integral_le_kernel
    (hσ₀ : MeasurableSet σ₀)
    (L : LengthFace (a+1) (oneWaistFace a)) (U : Fin (a+1) → ℝ)
    (hU : ∀ i, 0 ≤ U i) (e : Equiv.Perm (Fin (a+1))) (he : U ∘ e = L.val) :
    (∫⁻ Y : G.Moduli 0 (a+1) U,
      sameGScalar (W0.typeData 0 (a+1) hStable) D₀ off conjOff U hU Y
      ∂G.wpMeasure 0 (a+1) U) ≤ J.kernel L σ₀ᶜ := by
  obtain ⟨E,hE,hTransport⟩ :=
    WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W0 S 0 (a+1) hStable U hU e
  let hUe : ∀ i, 0 ≤ (U ∘ e) i := fun i => hU (e i)
  let φ (V : Fin (a+1) → ℝ) (hV : ∀ i, 0 ≤ V i) :=
    sameGScalar (W0.typeData 0 (a+1) hStable) D₀ off conjOff V hV
  have hφ (Y : G.Moduli 0 (a+1) U) : φ U hU Y = φ (U ∘ e) hUe (E Y) := by
    obtain ⟨X,rfl⟩ := ((D₀).toOriginal U hU).surjective Y
    obtain ⟨Z,hZ⟩ := ((D₀).toOriginal (U ∘ e) hUe).surjective (E ((D₀).toOriginal U hU X))
    revert hZ
    refine Quot.inductionOn X ?_
    intro ρ
    refine Quot.inductionOn Z ?_
    intro τ hZ
    change (D₀).toOriginal (U ∘ e) hUe (toModuli τ) =
      E ((D₀).toOriginal U hU (toModuli ρ)) at hZ
    obtain ⟨q,hq⟩ := hTransport ρ τ hZ.symm
    change sameGScalar _ _ off conjOff U hU
      ((D₀).toOriginal U hU (toModuli ρ)) =
      sameGScalar _ _ off conjOff (U ∘ e) hUe (E ((D₀).toOriginal U hU (toModuli ρ)))
    rw [←hZ]
    simp only [sameGScalar_toOriginal]
    exact offIntrinsicFrickeScreen_conjugate R₀ σ₀ _ _ q hq
  calc
    _ = ∫⁻ Y : G.Moduli 0 (a+1) U, φ (U ∘ e) hUe (E Y) ∂G.wpMeasure 0 (a+1) U :=
      lintegral_congr hφ
    _ = ∫⁻ Y : G.Moduli 0 (a+1) (U ∘ e), φ (U ∘ e) hUe Y ∂G.wpMeasure 0 (a+1) (U ∘ e) :=
      hE.lintegral_comp_emb E.measurableEmbedding _
    _ = ∫⁻ Y : G.Moduli 0 (a+1) L.val, φ L.val L.nonnegative Y ∂G.wpMeasure 0 (a+1) L.val := by
      have hv : (⟨U ∘ e,hUe⟩ : {V : Fin (a+1) → ℝ // ∀ i, 0 ≤ V i}) =
          ⟨L.val,L.nonnegative⟩ := Subtype.ext he
      exact congrArg (fun B : {V : Fin (a+1) → ℝ // ∀ i, 0 ≤ V i} =>
        ∫⁻ Y : G.Moduli 0 (a+1) B.val, φ B.val B.property Y ∂G.wpMeasure 0 (a+1) B.val) hv
    _ = ∫⁻ X : BorderedWP.Moduli R₀ L.val,
        moduliScalar R₀ off conjOff L.val X ∂(D₀).family.measure L.val L.nonnegative := by
      rw [← ((D₀).measure_preserving L.val L.nonnegative).lintegral_comp_emb
        ((D₀).toOriginal L.val L.nonnegative).measurableEmbedding]
      refine lintegral_congr fun X => ?_
      exact sameGScalar_toOriginal _ _ _ _ _ _ X
    _ ≤ ∫⁻ X : BorderedWP.Moduli R₀ L.val,
        (σ₀ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (moduliSlice R₀ L X)
        ∂(D₀).family.measure L.val L.nonnegative :=
      lintegral_mono (capFibre_off_le_indicator W0 a hStable σ₀ L)
    _ = J.kernel L σ₀ᶜ := by
      rw [J.kernel_at,Measure.map_apply (measurable_moduliSlice R₀ L) hσ₀.compl]
      change (∫⁻ X : BorderedWP.Moduli R₀ L.val,
        (moduliSlice R₀ L ⁻¹' σ₀ᶜ).indicator (1 : BorderedWP.Moduli R₀ L.val → ℝ≥0∞) X
        ∂(D₀).family.measure L.val L.nonnegative) = _
      exact lintegral_indicator_one (hσ₀.compl.preimage (measurable_moduliSlice R₀ L))

private theorem actual_capFibre_off_integral_le_kernel_reindexed
    (hσ₀ : MeasurableSet σ₀) {g₀ n₀ : ℕ} (st₀ : WP.Stable g₀ n₀)
    (hg₀ : g₀ = 0) (hn₀ : n₀ = a+1)
    (L : LengthFace (a+1) (oneWaistFace a)) (U : Fin n₀ → ℝ)
    (hU : ∀ i, 0 ≤ U i) (e : Fin (a+1) ≃ Fin n₀) (he : U ∘ e = L.val) :
    (∫⁻ Y : G.Moduli g₀ n₀ U,
      sameGScalar (W0.typeData g₀ n₀ st₀) (S.typeSource g₀ n₀ st₀)
        off conjOff U hU Y ∂G.wpMeasure g₀ n₀ U) ≤ J.kernel L σ₀ᶜ := by
  subst g₀
  subst n₀
  exact actual_capFibre_off_integral_le_kernel W0 S a hStable J σ₀ hσ₀ L U hU e he

end CapFibre

open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.CutSlot
open WP.V5.BoundaryRelabelProposal.Actual

/-- In the actual separating one-edge cut the same child-product integral
is controlled by the true cusp-first WP complement mass, keeping every
exterior component volume and the unique waist-length coordinate. -/
theorem actual_one_edge_cutOffFricke_child_product_bound
    {D₁ : MulticurveCutData n 1}
    (st₁ : ∀ c, WP.Stable (D₁.genus c) (D₁.boundaryCount c))
    (x : PositiveLengths 1) (c : Fin D₁.components) (hc : D₁.genus c = 0)
    (lab : Fin 1 ≃ CarrierSide D₁ c)
    (hStable : WP.Stable 0 (cuspCount D₁ c + 1))
    (J : JointBorderedTypeSource (S.typeSource 0 (cuspCount D₁ c + 1) hStable)
      (oneWaistFace (cuspCount D₁ c)))
    (K : Set (TotalModuli (W0.typeData 0 (cuspCount D₁ c + 1) hStable).referencePeripheral
      (oneWaistFace (cuspCount D₁ c))))
    (hK : MeasurableSet K) {m : ℕ}
    (b : Fin m → Deck (W0.typeData 0 (cuspCount D₁ c + 1) hStable).reference.val)
    (hb : Subgroup.closure (range b) = ⊤) :
    (∫⁻ Y : PieceTuple (G:=G) D₁ x.val,
      cutOffIntrinsicFrickeScreen
        (W0.typeData 0 (cuspCount D₁ c + 1) hStable).referencePeripheral K
        W0 S D₁ st₁ c ⟨x,Y⟩ ∂pieceWP (G:=G) D₁ x.val) ≤
      (∏ j ∈ Finset.univ.erase c,
        G.wpMeasure (D₁.genus j) (D₁.boundaryCount j) (D₁.boundaryLengths x.val j) univ) *
          J.kernel (oneWaistLengthFace (cuspCount D₁ c) x) Kᶜ := by
  let U := D₁.boundaryLengths x.val c
  let a := cuspCount D₁ c
  let e := cuspFirstOrdering D₁ c lab
  have hCount : D₁.boundaryCount c = a+1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have he : U ∘ e = (oneWaistLengthFace a x).val := by
    have hx : (fun i => x.val (edgeOf D₁ c lab i)) = x.val :=
      funext (fun i => congrArg x.val (Subsingleton.elim _ i))
    rw [show U ∘ e = _ from boundary_lengths_cusp_first D₁ c lab x.val,hx]
    rfl
  rw [cutOffIntrinsicFrickeScreen_lintegral_pieceWP _ K W0 S D₁ st₁ b hb hK c x]
  exact mul_le_mul_of_nonneg_left
    (actual_capFibre_off_integral_le_kernel_reindexed W0 S a hStable J K hK (st₁ c)
      hc hCount (oneWaistLengthFace a x) U (cutLengthFace D₁ x c).nonnegative e he)
    zero_le


end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
