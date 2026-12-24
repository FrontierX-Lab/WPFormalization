import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarCountMean

/-! The finite Q.7 census counts every original labelled one-waist
shape with the same constant in the WP attachment bound. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking
open WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicCusps

universe u v w

abbrev ActualCapStar (n : ℕ) :=
  Σ k : ↥(Finset.Icc 2 n), PlanarLabelBlocks n 1 (fun _ => k.val)

abbrev actualCapStarData (g : ℕ) {n : ℕ} (a : ActualCapStar n) : MulticurveCutData n 1 :=
  generalPlanarStarCut g n 1 (fun _ => a.1.val) a.2

theorem actualCapStarStable (g : ℕ) {n : ℕ} (hg : 2 ≤ g) (a : ActualCapStar n) :
    ∀ c, Stable ((actualCapStarData g a).genus c) ((actualCapStarData g a).boundaryCount c) :=
  generalPlanarStarCut_stable g n 1 (fun _ => a.1.val) a.2 hg
    (fun _ => (Finset.mem_Icc.mp a.1.property).1)

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}
local notation "cap" => Fin.succ (0 : Fin 1)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

theorem original_fixed_cap_attachment_star_census_mean_le_uniform
    (N : ClassicalBorderedWPSource W M)
    (I : ∀ (a k : ℕ) (st : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) st))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g n : ℕ} (hg : 3 ≤ g) (d : ℝ), d ≤ 1 →
      ∀ (β : ∀ X : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
        (hs : Stable g n), SourceLabelsAgree A hc β W hs →
      let D (a : ActualCapStar n) := actualCapStarData g a
      let st (a : ActualCapStar n) := actualCapStarStable g (by omega) a
      let k (a : ActualCapStar n) := cuspCount (D a) cap
      ∃ (hCapStable : ∀ a, Stable 0 (k a + 1))
        (f : ActualCapStar n → CoreGroup → ℝ≥0∞)
        (hfConj : ∀ a Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
          f a Γ = f a Δ)
        (F : ∀ (a : ActualCapStar n) (y : ActualPoint A hc β (D a) d),
          PieceTuple (G := G) (D a) (actualLengths A hc β (D a) d y).val),
        let Ψ a := cutIntrinsicNumericTest W N.slices (D a) (st a) (f a) (hfConj a) cap
        let V a := trueShapeSum A hc β (D a) d W N.slices (st a) (F a) (Ψ a)
        (∀ a, PointwiseReindexedFamily A hc β (D a) d W N.slices (st a) (F a)) ∧
        (∀ a (L : ℝ) (hL : 0 < L)
          (ρ : MarkedRepresentation (W.typeData 0 (k a + 1) (hCapStable a)).referencePeripheral
            (carrierBoundaryLengths (k a) (fun _ : Fin 1 => L))),
          f a (representedCoreGroup _ _ ρ) =
            nativeFixedCapAttachmentMajorant M (k a) (hCapStable a) L hL d
              (nativeSourcePoint N.slices 0 (k a) 1 (hCapStable a)
                (fun _ => L) (fun _ => hL) ρ)) ∧
        Measurable (fun X => ∑ a, V a X) ∧
        (∫⁻ X, (∑ a, V a X) ∂wpProbability G g n) ≤
          ENNReal.ofReal (C*d) *
            ∫⁻ X, (∑ a : ActualCapStar n,
              trueShapeLengthSum A hc β (D a) d (fun _ => 1) X) ∂wpProbability G g n := by
  obtain ⟨C,hC,hOne⟩ := original_fixed_cap_attachment_star_count_mean_le_uniform N I hCap
  refine ⟨C,hC,?_⟩
  intro g n hg d hd β hs hβ D st k
  have hEach (a : ActualCapStar n) := hOne hg (Finset.mem_Icc.mp a.1.property).1 a.2 d hd β hs hβ
  choose hCapStable f hfConj F hF hRead hMeas hMean using hEach
  refine ⟨hCapStable,f,hfConj,F,hF,hRead,?_,?_⟩
  · exact Finset.measurable_sum _ (fun a _ => hMeas a)
  let T (a : ActualCapStar n) := trueShapeLengthSum A hc β (D a) d (fun _ => 1)
  have hCount (a : ActualCapStar n) : Measurable (T a) := by
    have h11 : (g,n) ≠ (1,1) := fun e => by have h := congrArg Prod.fst e; omega
    have h20 : (g,n) ≠ (2,0) := fun e => by have h := congrArg Prod.fst e; omega
    exact (TrueCutClassical.genuine_marked_length_cut A hc W N.slices β hs hβ h11 h20 1 (D a)
      (st a) (generalPlanarStarCut_connected g n 1 (fun _ => a.1.val) a.2)
      (generalPlanarStarCut_euler g n 1 (fun _ => a.1.val) a.2) d (fun _ => 1) measurable_const).1
  let V (a : ActualCapStar n) := trueShapeSum A hc β (D a) d W N.slices (st a) (F a)
    (cutIntrinsicNumericTest W N.slices (D a) (st a) (f a) (hfConj a) cap)
  have hV (a : ActualCapStar n) : Measurable (V a) := hMeas a
  change (∫⁻ X, (∑ a, V a X) ∂wpProbability G g n) ≤
    ENNReal.ofReal (C*d) * ∫⁻ X, (∑ a, T a X) ∂wpProbability G g n
  calc
    _ = ∑ a, ∫⁻ X, V a X ∂wpProbability G g n :=
      lintegral_finsetSum Finset.univ (f := V) (fun a _ => hV a)
    _ ≤ ∑ a, ENNReal.ofReal (C*d) * ∫⁻ X, T a X ∂wpProbability G g n :=
      Finset.sum_le_sum (fun a _ => hMean a)
    _ = _ := by
      rw [lintegral_finsetSum Finset.univ (f := T) (fun a _ => hCount a),Finset.mul_sum]

end WP.V5.Stage1.PruningAttachment
