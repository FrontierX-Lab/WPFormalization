import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveCapTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledReferenceSphere

/-! The prescribed physical planar split has the same one-orbit integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Stage1.SphereEdge WP.RandomGeometry WP.V5.Spectral WP.V5.Stage1.PruningAttachment

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc}
  (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)

open WP.V5.Stage1.CoherentLift
open WP.V5.Local.BasedCarrier

theorem reference_orbit_test_eq_of_conjugate
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (M : GeometricMarkingGroup P) {x y : Deck R.val} (g : M.geometricAut)
    (h : pslConjugateOrInverse (g.val x) y)
    (L : Fin n → ℝ) (f : ℝ → ℝ≥0∞) :
    referenceOrbitLengthTest (L:=L) M x f = referenceOrbitLengthTest M y f := by
  have hEq : ReferenceWordOrbit M x = ReferenceWordOrbit M y := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨a*g⁻¹,Quot.sound ?_⟩
      have hAct := pslConjugateOrInverse_map (a*g⁻¹).val h
      change pslConjugateOrInverse (a.val (g.val.symm (g.val x))) _ at hAct
      rw [MulEquiv.symm_apply_apply] at hAct
      exact pslConjugateOrInverse_equivalence.symm hAct
    · rintro ⟨a,rfl⟩
      exact ⟨a*g,Quot.sound (pslConjugateOrInverse_map a.val h)⟩
  funext p
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
  have hp : BorderedWP.toModuli ρ = p := hρ
  rw [←hp,referenceOrbitLengthTest_toModuli,referenceOrbitLengthTest_toModuli,hEq]

set_option maxHeartbeats 1800000 in
-- The marked physical split and native components use different enumerations of the same labels.
set_option maxRecDepth 5500 in
-- The reference axis and mixed marked representations retain their original dependent types.
theorem actual_fixed_positive_planar_orbit_integration
    (a m : ℕ) (hs : Stable 0 (a + m + 1)) :
    ClassicalFixedPositivePlanarOrbitIntegration (a:=a) (l:=m) (Slices.typeSource _ _ hs) := by
  classical
  intro ha hm L hL b I hc hSplit f hf
  let S := W₀.typeData _ _ hs
  let R := S.reference
  let P := S.referencePeripheral
  let k := a + m
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let J := I.map Fin.castSuccEmb
  have hj : Fin.last (a + m) ∉ J := by
    simp [J,Finset.mem_map,Fin.castSucc_ne_last]
  have hJ : J.card = m := (Finset.card_map _).trans hc
  obtain ⟨E,j,hCut,hInt⟩ :=
    exists_actual_positive_cap_orbit_integral W₀ Slices J hj hJ ha hm L hL hs l
  let a₀ := E.axis (j 0)
  have hConst : (fun i => E.axis (j i)) = fun _ : Fin 1 => a₀ := by
    funext i
    rw [Subsingleton.elim i 0]
  have hExists := exists_actual_cap_component_labels P l E j J hCut
  rw [hConst] at hExists
  obtain ⟨w,hw⟩ := hExists
  obtain ⟨ρ,β,hβ,hSimple,c,r,hr,hOpp,hRead⟩ := hSplit
  obtain ⟨α,hα,hA⟩ := exists_marked_axis_on_positive_face P l ρ a₀ (E.simple (j 0))
  obtain ⟨v,r',hr',hOpp',hRead'⟩ := exists_actual_marked_cap_shores P ρ a₀ (fun _ => hL)
    (E.simple (j 0)) α hA hα J hj w hw
  obtain ⟨D⟩ := actual_reference_punctured_filling_plane P l E (Fin.last k)
  have he : Fin.natAdd k (0 : Fin 1) = Fin.last k := by apply Fin.ext; simp
  have hLen : 0 < carrierBoundaryLengths k (fun _ : Fin 1 => L) (Fin.last k) := by
    rw [←he,carrierBoundaryLengths,Fin.append_right]
    exact hL
  have hAvoidA := marked_reference_cut_avoids_positive_cuff ρ a₀ α hα (Fin.last k) hLen
  have hAvoidB := marked_reference_cut_avoids_positive_cuff ρ b β hβ (Fin.last k) hLen
  have hrB : r.val ∈ axisSet (markedReferenceDeckEquiv ρ (P.generator (Fin.last k)) : PSL2) := by
    rw [←he]
    exact hr
  obtain ⟨g,hg⟩ := actual_marked_cut_word_orbit_of_eq_opposite_cusp_partition P l ρ
    (fun _ => hL) S.markingGroup D α β hA (hSimple.1 0) hAvoidA hAvoidB r' hr' r hrB
      v c hOpp' (Ne.symm hOpp) (fun i => (hRead' i).symm.trans (by
        rw [←hRead i]
        simp [J,Finset.mem_map]))
  rw [hα,hβ,MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply] at hg
  have h := hInt f hf
  let x : Fin 1 → ℝ := fun _ => L
  have hOrbit := reference_orbit_test_eq_of_conjugate S.markingGroup g hg
    (carrierBoundaryLengths (a + m) x) f
  dsimp only at h ⊢
  rw [←hOrbit]
  exact h

end WP.V5.GenuineChildCut
