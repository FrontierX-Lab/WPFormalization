import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalMarkedCapIntensity
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeMask

/-! Exact intrinsic-test transport to the original normalized cap mark.
In particular the cut reads the isometry saturation of a Fricke screen. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.GenuineChildCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)

section MarkMass

variable {m : ℕ} (hsCap : WP.Stable 0 m) {zeroFace : Set (Fin m)}

local notation "B" => W.typeData 0 m hsCap
local notation "R" => ClassicalWPTypeSource.referencePeripheral B
local notation "D" => S.typeSource 0 m hsCap
local notation "CoreGroup" =>
  {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable (test : CoreGroup → ℝ≥0∞)
  (hInvariant : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
    test Γ = test Δ)

/-- The original cap integral is invariant under reordering labels and
equals the corresponding mass in the actual Fricke kernel. -/
theorem actual_cap_cut_test_lintegral_eq_mark_mass
    (capKernel : JointBorderedTypeSource D zeroFace) (hMeas : Measurable test)
    (L : LengthFace m zeroFace) (U : Fin m → ℝ)
    (hU : ∀ i, 0 ≤ U i) (e : Equiv.Perm (Fin m)) (he : U ∘ e = L.val) :
    (∫⁻ Y : G.Moduli 0 m U, sameGScalar B D test hInvariant U hU Y ∂G.wpMeasure 0 m U) =
      ∫⁻ X, totalModuliScalar R test hInvariant zeroFace X ∂capKernel.kernel L := by
  obtain ⟨E,hMeasure,hTransport⟩ :=
    WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W S 0 m hsCap U hU e
  let hUe : ∀ i, 0 ≤ (U ∘ e) i := fun i => hU (e i)
  let φ (V : Fin m → ℝ) (hV : ∀ i, 0 ≤ V i) :=
    sameGScalar B D test hInvariant V hV
  have hE (Y : G.Moduli 0 m U) : φ U hU Y = φ (U ∘ e) hUe (E Y) := by
    obtain ⟨X,rfl⟩ := ((D).toOriginal U hU).surjective Y
    obtain ⟨Y,hY⟩ := ((D).toOriginal (U ∘ e) hUe).surjective (E ((D).toOriginal U hU X))
    revert hY
    refine Quot.inductionOn X ?_
    intro ρ
    refine Quot.inductionOn Y ?_
    intro τ hY
    change (D).toOriginal (U ∘ e) hUe (toModuli τ) =
      E ((D).toOriginal U hU (toModuli ρ)) at hY
    obtain ⟨q,hq⟩ := hTransport ρ τ hY.symm
    change sameGScalar B D test hInvariant U hU ((D).toOriginal U hU (toModuli ρ)) =
      sameGScalar B D test hInvariant (U ∘ e) hUe (E ((D).toOriginal U hU (toModuli ρ)))
    rw [← hY]
    simp only [sameGScalar_toOriginal]
    exact hInvariant _ _ q hq
  have hScalar := totalScalar_measurable_of_quotient_borel R test hInvariant hMeas zeroFace
    (totalQuotientBorel_of_classical R zeroFace)
  have hIntegral :
      (∫⁻ Y : G.Moduli 0 m U, φ U hU Y ∂G.wpMeasure 0 m U) =
        ∫⁻ X, totalModuliScalar R test hInvariant zeroFace X ∂capKernel.kernel L := by
    calc
      _ = ∫⁻ Y, φ (U ∘ e) hUe (E Y) ∂G.wpMeasure 0 m U := lintegral_congr hE
      _ = ∫⁻ Y, φ (U ∘ e) hUe Y ∂G.wpMeasure 0 m (U ∘ e) :=
        hMeasure.lintegral_comp_emb E.measurableEmbedding _
      _ = ∫⁻ Y, φ L.val L.nonnegative Y ∂G.wpMeasure 0 m L.val := by
        have hFace : (⟨U ∘ e,hUe⟩ : {V : Fin m → ℝ // ∀ i, 0 ≤ V i}) =
            ⟨L.val,L.nonnegative⟩ := Subtype.ext he
        exact congrArg (fun V : {V : Fin m → ℝ // ∀ i, 0 ≤ V i} =>
          ∫⁻ Y, φ V.val V.property Y ∂G.wpMeasure 0 m V.val) hFace
      _ = ∫⁻ X, moduliScalar R test hInvariant L.val X ∂(D).family.measure L.val L.nonnegative := by
        rw [← ((D).measure_preserving L.val L.nonnegative).lintegral_comp_emb
          ((D).toOriginal L.val L.nonnegative).measurableEmbedding]
        exact lintegral_congr (sameGScalar_toOriginal B D test hInvariant L.val L.nonnegative)
      _ = _ := by
        rw [capKernel.kernel_at, lintegral_map hScalar (measurable_moduliSlice R L)]
        exact lintegral_congr (fun X => (totalModuliScalar_moduliSlice R test hInvariant L X).symm)
  exact hIntegral

end MarkMass

variable {j : ℕ} (hsCap : WP.Stable 0 (j + 3))

local notation "B" => W.typeData 0 (j + 3) hsCap
local notation "R" => ClassicalWPTypeSource.referencePeripheral B
local notation "D" => S.typeSource 0 (j + 3) hsCap
local notation "CoreGroup" =>
  {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable (test : CoreGroup → ℝ≥0∞)
  (hInvariant : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
    test Γ = test Δ)

/-- An intrinsic holonomy test in the original cut labels is integrated
exactly by the normalized cusp-first WP mark. This keeps the actual
test on both sides, including when the mark is an intrinsic screen. -/
theorem actual_cap_cut_test_lintegral_eq_original_wp_mark
    (capKernel : JointBorderedTypeSource D (oneWaistFace (j + 2)))
    (hMeas : Measurable test)
    (L : LengthFace (j + 3) (oneWaistFace (j + 2))) (U : Fin (j + 3) → ℝ)
    (hU : ∀ i, 0 ≤ U i) (e : Equiv.Perm (Fin (j + 3))) (he : U ∘ e = L.val) :
    (capKernel.kernel L univ)⁻¹ *
      (∫⁻ Y : G.Moduli 0 (j + 3) U, sameGScalar B D test hInvariant U hU Y
        ∂G.wpMeasure 0 (j + 3) U) =
      (∫⁻ X, totalModuliScalar R test hInvariant (oneWaistFace (j + 2)) X
        ∂originalCapMarkMeasure capKernel L) := by
  rw [originalCapMarkMeasure, lintegral_smul_measure, smul_eq_mul,
    actual_cap_cut_test_lintegral_eq_mark_mass W S hsCap test hInvariant
      capKernel hMeas L U hU e he]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
