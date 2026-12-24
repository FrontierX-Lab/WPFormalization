import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SubcubicActualSpectralReadout
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapMeans
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualSelectedCutoff

/-! The literal marked P.3 screen and the actual centered P.2 trial use
the same compact-mark cap candidates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology Classical
universe u v w z

namespace WP.V5.DenseCapCount

open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix WP.V5.DenseShifts
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.DenseScales
open WP.V5.CuspOpening WP.V5.DenseGeometry WP.V5.GenuineChildCut WP.V5.EndpointWaists

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- A sound marked acceptance screen on the actual subcubic catalogue
induces the original positive spectral count for any fixed disjoint
selected family. The marked child used in the screen is the actual
planar chamber used by the trial. -/
theorem original_subcubic_p2_prefix_of_marked_score_caps (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hCollapse : CollapseWindow n) (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (R b Cₐ Cₑ : ℝ) (hR : 0 ≤ R) (hb : 0 < b) (hA : 0 ≤ Cₐ) (hE : 0 < Cₑ)
    (r : ℕ) (M : ℝ≥0) (hM : 0 < M)
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _=>0), Fin (n g) ≃
      ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group) :
    ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _=>0)),
      let B := A.model g (n g) X
      let l := chosenSourceLift B.surface
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
      let Y := (denseCollapseCutoffs P g (n g)).2.2 + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
      let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
      let J := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
      let L := fun j : J => capScoreRadius P g (n g) (j.val+2) R
      let O := fun j : J => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
      ∀ (F : ∀ j : J, ∀ o : O j, OriginalCapChildFamily T (hc:=hc) (L j) (β g) o)
        (E : ∀ j : J, ∀ o : O j, ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x)),
      (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j) W Slices
        (T.cut_stable o.val) (F j o)) →
      (∀ j o x, physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
        (originalCapOrbitChild T o) x a e ⊆ E j o x) →
      ∀ (s : Fin r → NativeScoreCapCandidates A hc T (β g) X R (Icc (1:ℝ) 2)),
      let j := fun i => (s i).1
      let o := fun i => (s i).2.1
      let p (i : Fin r) : ActualPoint A hc (β g) (T.cut (o i).val) (L (j i)) := ⟨X,(s i).2.2⟩
      let σ := fun i => (p i).2.val
      let I := fun i => (p i).2.property.some
      let d := fun i => (I i).vertexEquiv.symm (originalCapOrbitChild T (o i))
      let J₀ := fun i => MarkedCut.orderedCut l.group (nativeTuple B (hc g (n g) X) l (σ i))
      let z := fun i => nativeMarkedCutChildPoint B (hc g (n g) X) l (β g X) (σ i) (d i)
      (∀ i, F (j i) (o i) (p i) (originalCapOrbitChild T (o i)) ∉
        E (j i) (o i) (actualLengths A hc (β g) (T.cut (o i).val) (L (j i)) (p i))) →
      Pairwise (fun i j => Disjoint (ambientComponentImage l.group (J₀ i) (z i))
        (ambientComponentImage l.group (J₀ j) (z j))) →
      r ≤ (readout.point g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) := by
  have hTrial := original_subcubic_p2_prefix_from_native_cutoffs W hG readout n hn hCollapse hsub
    R b Cₐ Cₑ hR hb hA hE r M hM
  filter_upwards [hTrial,eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g hTrial hg hn₂
  intro X B l K L₀ Y a e J L O F E hF hSound s j o p σ I d J₀ z hAccept hDis
  let _ : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let _ : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let k (i : Fin r) := (j i).val+2
  have hMark (i : Fin r) : capMark g (n g) (k i) ∈ Icc (1:ℝ) 2 := by
    have hIndex := (j i).property
    change (j i).val ∈ capScoreMarkIndices g (n g) (Icc (1:ℝ) 2) at hIndex
    unfold capScoreMarkIndices at hIndex
    simp only [Finset.mem_filter] at hIndex
    exact hIndex.2
  have hS := (dense_parameters_positive P g (n g) hg hn₂).2.2.2.2
  have hLen (i : Fin r) : L (j i) ≤ L₀ := by
    have hCap := (subcubic_cap_size_band P hg hn₂ (hMark i)).2
    change R*((k i:ℝ)-1)/denseS P g (n g) ≤ L₀
    calc
      _ ≤ R*(2*K)/denseS P g (n g) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCap hR) hS.le
      _ = _ := by
        change R*(2*K)/denseS P g (n g) = 2*R*(K/denseS P g (n g))
        ring
  let τ (i : Fin r) : Window B 1 L₀ := ⟨(σ i).val,(σ i).property.1,(σ i).property.2.1,
    (σ i).property.2.2.1,fun η => ((σ i).property.2.2.2 η).trans (hLen i)⟩
  have hTop (i : Fin r) : (descriptor B (hc g (n g) X) l (β g X) (τ i)).genus (d i) = 0 ∧
      (descriptor B (hc g (n g) X) l (β g X) (τ i)).boundaryCount (d i) = k i+1 := by
    change (actualDescriptor A hc (β g) (T.cut (o i).val) (L (j i)) (p i)).genus (d i) = 0 ∧
      (actualDescriptor A hc (β g) (T.cut (o i).val) (L (j i)) (p i)).boundaryCount (d i) = k i+1
    have he : (I i).vertexEquiv (d i) = originalCapOrbitChild T (o i) :=
      (I i).vertexEquiv.apply_symm_apply _
    refine ⟨((I i).genus_eq (d i)).symm.trans ?_,((I i).boundaryCount_eq (d i)).trans ?_⟩
    · exact (congrArg (T.cut (o i).val).genus he).trans (original_cap_orbit_child_genus T (o i))
    · exact (congrArg (T.cut (o i).val).boundaryCount he).trans
        (original_cap_orbit_child_boundary_count T (o i))
  have hCut (i : Fin r) : HasOpeningCutoff (pieceGroup l.group (J₀ i) (z i))
      (OrbitSurface.projection (pieceGroup l.group (J₀ i) (z i)) '' pieceDomain l.group (J₀ i) (z i)) a e := by
    have hGood : F (j i) (o i) (p i) (originalCapOrbitChild T (o i)) ∉
        physicalBadOpeningFibre Slices (T.cut (o i).val) (T.cut_stable (o i).val)
          (originalCapOrbitChild T (o i)) (actualLengths A hc (β g) (T.cut (o i).val) (L (j i)) (p i)) a e :=
      fun h => hAccept i (hSound _ _ _ h)
    obtain ⟨I',_,hCut,_⟩ := actual_selected_child_has_opened_cutoff Slices T (β g) (L (j i))
      (o i) (F (j i) (o i)) (hF (j i) (o i)) (p i) a e hGood
    have he : I'.vertexEquiv (d i) = originalCapOrbitChild T (o i) :=
      original_cap_orbit_child_unique T hg (o i) _ ((I'.genus_eq (d i)).trans (hTop i).1)
    have he' : I'.vertexEquiv.symm (originalCapOrbitChild T (o i)) = d i :=
      I'.vertexEquiv.symm_apply_eq.mpr he.symm
    let Cut (c : Fin (descriptor B (hc g (n g) X) l (β g X) (σ i)).components) :=
      let z' := nativeMarkedCutChildPoint B (hc g (n g) X) l (β g X) (σ i) c
      HasOpeningCutoff (pieceGroup l.group (J₀ i) z')
        (OrbitSurface.projection (pieceGroup l.group (J₀ i) z') '' pieceDomain l.group (J₀ i) z') a e
    change Cut (I'.vertexEquiv.symm (originalCapOrbitChild T (o i))) at hCut
    change Cut (d i)
    rwa [he'] at hCut
  exact hTrial X (β g X) τ d k hMark hTop hDis hCut

end WP.V5.DenseCapCount
