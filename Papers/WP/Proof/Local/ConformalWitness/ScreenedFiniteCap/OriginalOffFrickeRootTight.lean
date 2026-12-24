import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeRootFibre
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickeLengthFibre
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeRetainedRadius
import Papers.WP.Proof.Critical.CutBoundaryEnvelope

/-! Uniform compact-screen omission for the actual original WP area-root
mass of the fixed-size cap (X.1). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped Classical ENNReal Topology BigOperators UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.ParabolicMean
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.Stage1.PositivePlanar
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.RandomGeometry WP.V5.OuterAssembly WP.V5.CutEdgeReindex

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W)
  (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (j : ℕ)

local notation "B₀" m => A.model (gs m) (ns m)
local notation "Γ₀" m => SB.group (gs m) (ns m) (hs m)
local notation "β" m => sourceCuspEquiv W (gs m) (ns m) (hs m)
local notation "Blocks" m => PlanarLabelBlocks (ns m) 1 (fun _ => j+2)
local notation "D[" m ", " f "]" => generalPlanarStarCut (gs m) (ns m) 1 (fun _ => j+2) f
local notation "stD[" m ", " f ", " hg "]" => generalPlanarStarCut_stable
  (gs m) (ns m) 1 (fun _ => j+2) f hg (fun _ => by omega)
local notation "cap" => Fin.succ (0 : Fin 1)

/-- Uniform compact removal for the interior-root mass of the original
fixed-type WP cap on the original normalized area-rooted surfaces. -/
theorem actual_wp_offFricke_inside_root_uniform_small
    (C : QuotientClassicalGeometry) (L : ℝ) (hL : 0 ≤ L)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (hsCap : WP.Stable 0 (j+3))
    (J : JointBorderedTypeSource (S.typeSource 0 (j+3) hsCap) (oneWaistFace (j+2)))
    [T2Space (TotalModuli (W.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))]
    [LocallyCompactSpace (TotalModuli (W.typeData 0 (j+3) hsCap).referencePeripheral (oneWaistFace (j+2)))] :
    let R := (W.typeData 0 (j+3) hsCap).referencePeripheral
    ∃ σ : ℕ → Set (TotalModuli R (oneWaistFace (j+2))),
      Monotone σ ∧ (∀ i, IsCompact (σ i) ∧ MeasurableSet (σ i)) ∧ (⋃ i, σ i) = univ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        ∃ (hg₂ : 2 ≤ gs m) (F : ∀ (f : Blocks m) (p : ActualPoint A hc (β m) D[m,f] L),
          PieceTuple (G:=G) D[m,f] (actualLengths A hc (β m) D[m,f] L p).val),
          (∀ (f : Blocks m) (p : ActualPoint A hc (β m) D[m,f] L),
            ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc (β m) D[m,f] L p) D[m,f],
              cutOffIntrinsicFrickeScreen R (σ i) W S D[m,f] stD[m,f,hg₂] cap
                (decode A hc (β m) D[m,f] L W S stD[m,f,hg₂] (F f) p) =
                  physicalOffIntrinsicFrickeScreen R (σ i)
                    (actualPiece A hc (β m) D[m,f] L p (a.vertexEquiv.symm cap)).model.surface) ∧
          (∫⁻ X, ∫⁻ q, (∑ f : Blocks m,
              originalOffFrickeInsideRootSum hc (hs m) L W S D[m,f] stD[m,f,hg₂]
                R (σ i) cap (F f) j X q) ∂WP.V5.Local.Representation.areaRootLaw ((Γ₀ m) X)
                ∂wpProbability G (gs m) (ns m)) < ε := by
  dsimp only
  obtain ⟨σ,hMono,hSets,hCover,hTight⟩ :=
    actual_fixed_cap_waist_outside_fricke_tight_for_edge_box J L hL gs ns hs hg lam hlam hd
  refine ⟨σ,hMono,hSets,hCover,?_⟩
  intro ε hε
  let U := ENNReal.ofReal (localFiniteCapArea j)
  have hU : U+1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  have hδ : 0 < ε/(U+1) := ENNReal.div_pos hε.ne' hU
  filter_upwards [hTight _ hδ] with i hi
  filter_upwards [hi,hg.eventually_ge_atTop (j+3),(tendsto_order.mp hd).1 0 hlam] with m hm hmG hmD
  have hn : 1 ≤ ns m := by
    by_contra h
    have h0 : ns m = 0 := by omega
    simp [h0] at hmD
  have hVolume := WP.Critical.cut_volumeModel_pos P (gs m) (ns m) hn (hs m)
  have hg₃ : 3 ≤ gs m := by omega
  have hArea : 2 * ENNReal.ofReal (localFiniteCapArea (j+2-2)) <
      ENNReal.ofReal (physicalArea (gs m) (ns m)) := by
    have hG : (j : ℝ)+3 ≤ (gs m : ℝ) := by exact_mod_cast hmG
    have hN : 0 ≤ (ns m : ℝ) := Nat.cast_nonneg _
    rw [Nat.add_sub_cancel,show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply (ENNReal.ofReal_lt_ofReal_iff (physicalArea_pos _ _ (hs m))).mpr
    unfold localFiniteCapArea physicalArea
    calc
      _ = (2*Real.pi) * (2*((j : ℝ)+1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  obtain ⟨r,b,hb⟩ := exists_actual_fricke_reference_generators (W.typeData 0 (j+3) hsCap)
  obtain ⟨F,hRead,hMean⟩ := actual_wp_offFricke_inside_root_mean_le hc (hs m) L W S
    (by omega : 2 ≤ j+2) hsCap J (σ i) hg₃ hVolume C hArea (hSets i).2 b hb
  refine ⟨by omega,F,hRead,hMean.trans_lt ?_⟩
  rw [Nat.add_sub_cancel]
  have hProduct := ENNReal.mul_lt_of_lt_div hm
  rw [mul_comm] at hProduct
  exact (mul_le_mul_of_nonneg_right (le_add_right (le_refl U)) zero_le).trans_lt hProduct

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
