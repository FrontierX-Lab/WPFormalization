import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeMask

/-! A jointly Borel intrinsic numeric weight on the original WP cut,
with exact physical relabelling and full exterior WP masses. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane Classical BigOperators

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity WP.V5.GenuineChildCut

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
  {n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  (f : CoreGroup → ℝ≥0∞)
  (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)

def cutIntrinsicNumericTest (c : Fin D.components)
    (t : CutModuli (W0 := W) (D := D) S st) : ℝ≥0∞ :=
  totalModuliScalar (pieceReference W D st c) f hfConj
    (zeroSlots D c) ((cutModuliToTotal W S D st t).2 c)

theorem measurable_cutIntrinsicNumericTest (hf : Measurable f) (c : Fin D.components) :
    Measurable (cutIntrinsicNumericTest W S D st f hfConj c) := by
  have hm : Measurable (fun t : CutModuli (W0 := W) (D := D) S st =>
      (cutModuliToTotal W S D st t).2 c) :=
    (measurable_pi_apply c).comp (measurable_snd.comp
      (comap_measurable (cutModuliToTotal W S D st)))
  exact (totalScalar_measurable_of_quotient_borel (pieceReference W D st c) f hfConj hf
    (zeroSlots D c) (totalQuotientBorel_of_classical _ _)).comp hm

theorem cutIntrinsicNumericTest_of_representedBy (c : Fin D.components)
    (t : CutModuli (W0 := W) (D := D) S st)
    (ρ : PieceRepresentation W D st t.1.val c) (hρ : representedBy W S D st t c ρ) :
    cutIntrinsicNumericTest W S D st f hfConj c t =
      f (representedCoreGroup (pieceReference W D st c) (D.boundaryLengths t.1.val c) ρ) := by
  unfold cutIntrinsicNumericTest cutModuliToTotal
  rw [totalModuliScalar_moduliSlice]
  change (S.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D t.1 c).nonnegative (toModuli ρ) = t.2 c at hρ
  rw [←hρ]
  simp only [MeasurableEquiv.symm_apply_apply,moduliScalar_toModuli]
  rfl

theorem cutIntrinsicNumericTest_invariant (c : Fin D.components)
    (hc : ∀ d, D.genus d = D.genus c → d = c) :
    InvariantObservable W S D st (cutIntrinsicNumericTest W S D st f hfConj c) := by
  intro t u htu
  obtain ⟨_,a,ha⟩ := htu
  have hVertex : a.vertexEquiv c = c := hc _ (a.genus_eq c)
  obtain ⟨ρ,τ,q,hρ,hτ,hq,_⟩ := ha c
  calc
    _ = f (representedCoreGroup (pieceReference W D st c) (D.boundaryLengths t.1.val c) ρ) :=
      cutIntrinsicNumericTest_of_representedBy W S D st f hfConj c t ρ hρ
    _ = f (representedCoreGroup (pieceReference W D st (a.vertexEquiv c))
        (D.boundaryLengths u.1.val (a.vertexEquiv c)) τ) := hfConj _ _ q hq
    _ = cutIntrinsicNumericTest W S D st f hfConj (a.vertexEquiv c) u :=
      (cutIntrinsicNumericTest_of_representedBy W S D st f hfConj _ u τ hτ).symm
    _ = _ := congrArg (fun d => cutIntrinsicNumericTest W S D st f hfConj d u) hVertex

theorem cutIntrinsicNumericTest_lintegral_pieceWP (hf : Measurable f)
    (c : Fin D.components) (x : PositiveLengths r) :
    let L := cutLengthFace D x c
    (∫⁻ Y : PieceTuple (G := G) D x.val,
      cutIntrinsicNumericTest W S D st f hfConj c ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) =
      (∏ j ∈ Finset.univ.erase c,
        G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j) univ) *
      ∫⁻ Y, sameGScalar (W.typeData _ _ (st c)) (S.typeSource _ _ (st c))
        f hfConj L.val L.nonnegative Y ∂G.wpMeasure (D.genus c) (D.boundaryCount c) L.val := by
  let L := cutLengthFace D x c
  let ref := pieceReference W D st c
  let p := S.typeSource (D.genus c) (D.boundaryCount c) (st c)
  let φ := sameGScalar (W.typeData _ _ (st c)) p f hfConj L.val L.nonnegative
  let μ (j : Fin D.components) :=
    G.wpMeasure (D.genus j) (D.boundaryCount j) (D.boundaryLengths x.val j)
  have hφ : Measurable φ := by
    have hTotal := totalScalar_measurable_of_quotient_borel ref f hfConj hf (zeroSlots D c)
      (totalQuotientBorel_of_classical _ _)
    have hS := (hTotal.comp (measurable_moduliSlice ref L)).comp
      (p.toOriginal L.val L.nonnegative).symm.measurable
    simpa only [φ,sameGScalar,Function.comp_def,totalModuliScalar_moduliSlice] using hS
  let (j : Fin D.components) : IsFiniteMeasure (μ j) :=
    ⟨(G.finite_volume _ _ _ (st j) (cutLengthFace D x j).nonnegative).lt_top⟩
  have hObs (Y : PieceTuple (G := G) D x.val) :
      cutIntrinsicNumericTest W S D st f hfConj c ⟨x,Y⟩ = φ (Y c) :=
    totalModuliScalar_moduliSlice ref f hfConj L _
  change (∫⁻ Y : PieceTuple (G := G) D x.val,
      cutIntrinsicNumericTest W S D st f hfConj c ⟨x,Y⟩ ∂Measure.pi μ) = _
  rw [lintegral_congr hObs, ←lintegral_map hφ (measurable_pi_apply c),
    Measure.pi_map_eval,lintegral_smul_measure,smul_eq_mul]
  rfl

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
