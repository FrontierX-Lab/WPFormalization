import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapCutCountMean
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarIndex
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarCutBoundary

/-! Uniform Q.7 control for every genuine one-waist labelled planar star,
with the original WP probability and the same unweighted count. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps

universe u v w

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}
local notation "cap" => Fin.succ (0 : Fin 1)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

theorem original_fixed_cap_attachment_star_count_mean_le_uniform
    (N : ClassicalBorderedWPSource W M)
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n k : ℕ}
      (hg : 3 ≤ g) (hk : 2 ≤ k)
      (q : PlanarLabelBlocks n 1 (fun _ => k)) (d : ℝ), d ≤ 1 →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
        (hs : Stable g n) (hβ : SourceLabelsAgree A hc β W hs),
      let D := generalPlanarStarCut g n 1 (fun _ => k) q
      let st := generalPlanarStarCut_stable g n 1 (fun _ => k) q (by omega) (fun _ => hk)
      ∃ (hCapStable : Stable 0 (cuspCount D cap + 1))
        (f : CoreGroup → ℝ≥0∞)
        (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
        (F : ∀ p : ActualPoint A hc β D d, PieceTuple (G := G) D (actualLengths A hc β D d p).val),
        let Ψ := cutIntrinsicNumericTest W N.slices D st f hfConj cap
        PointwiseReindexedFamily A hc β D d W N.slices st F ∧
        (∀ (L : ℝ) (hL : 0 < L)
          (ρ : MarkedRepresentation (W.typeData 0 (cuspCount D cap + 1) hCapStable).referencePeripheral
            (carrierBoundaryLengths (cuspCount D cap) (fun _ : Fin 1 => L))),
          f (representedCoreGroup _ _ ρ) =
            nativeFixedCapAttachmentMajorant M (cuspCount D cap) hCapStable L hL d
              (nativeSourcePoint N.slices 0 (cuspCount D cap) 1 hCapStable
                (fun _ => L) (fun _ => hL) ρ)) ∧
        Measurable (trueShapeSum A hc β D d W N.slices st F Ψ) ∧
        (∫⁻ X, trueShapeSum A hc β D d W N.slices st F Ψ X ∂wpProbability G g n) ≤
          ENNReal.ofReal (C*d) *
            ∫⁻ X, trueShapeLengthSum A hc β D d (fun _ => 1) X ∂wpProbability G g n := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_cap_attachment_count_mean_le_uniform N I hCap
  refine ⟨C,hC,?_⟩
  intro g n k hg hk q d hd β hs hβ D st
  have hPlanar : D.genus cap = 0 := by simp only [D,generalPlanarStarCut,Fin.succ_ne_zero,ite_false]
  have hUnique (a : Fin D.components) (ha : D.genus a = D.genus cap) : a = cap :=
    original_star_unique_genus_zero (by omega) q a (ha.trans hPlanar)
  let lab : Fin 1 ≃ CarrierSide D cap :=
    (Equiv.ofUnique (Fin 1) Unit).trans (generalPlanarStarLeafEdgeEquiv g n 1 (fun _ => k) q 0)
  have hK : cuspCount D cap = k := by
    rw [cuspCount_eq]
    exact (Fintype.card_congr (generalPlanarStarLeafCuspEquiv g n 1 (fun _ => k) q 0).symm).trans
      (Fintype.card_fin k)
  have hCapStable : Stable 0 (cuspCount D cap + 1) := by
    unfold Stable
    omega
  have h11 : (g,n) ≠ (1,1) := fun e => by have h := congrArg Prod.fst e; omega
  have h20 : (g,n) ≠ (2,0) := fun e => by have h := congrArg Prod.fst e; omega
  exact ⟨hCapStable,hBound D st cap hPlanar hUnique lab (hK.symm ▸ hk) hCapStable d hd
    β hs hβ h11 h20 (generalPlanarStarCut_connected g n 1 (fun _ => k) q)
    (generalPlanarStarCut_euler g n 1 (fun _ => k) q)⟩

end WP.V5.Stage1.PruningAttachment
