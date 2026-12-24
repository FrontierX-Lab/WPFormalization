import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositiveCapAllocation

/-! Full fixed-length orbit integral for an actual measured cuff of the given labelled type. -/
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
  {a m : ℕ} (I : Finset (Fin (a + m + 1))) (hI : Fin.last (a + m) ∉ I)
  (hcard : I.card = m) (ha : 1 ≤ a) (hm : 2 ≤ m)
  (L : ℝ) (hL : 0 < L)

local notation "D" => capCut I
local notation "extL" => carrierBoundaryLengths (a + m) (fun _ : Fin 1 => L)
local notation "testMass" t:max =>
  ENNReal.ofReal (
    wpVolume G 0 (a + 2) (activeBoundaryLengths (show 2 ≤ a + 2 by omega) ![L,t]) *
    wpVolume G 0 (m + 1) (activeBoundaryLengths (show 1 ≤ m + 1 by omega)
      (fun _ : Fin 1 => t)) * t)

include hI hcard ha hm hL in
theorem positive_cap_fibre_scalar (x : PositiveLengths 1) :
    (Measure.pi fun c => G.wpMeasure ((D).genus c) ((D).boundaryCount c)
      (inheritedCutLengths (D) c extL x.val)) univ * ENNReal.ofReal (x.val 0) =
        testMass (x.val 0) := by
  classical
  have hc : (Finset.univ \ I).card = a + 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have hs := capCut_stable I (by omega) (by omega)
  have h0 : (D).boundaryCount 0 = m + 1 := by
    rw [one_edge_boundaryCount (D) (capCut_connected I) rfl,capCut_cusps_zero,hcard]
  have h1 : (D).boundaryCount 1 = a + 2 := by
    rw [one_edge_boundaryCount (D) (capCut_connected I) rfl,capCut_cusps_one,hc]
  let A (c : Fin 2) := inheritedCutLengths (D) c extL x.val
  have hN (c : Fin 2) (i : Fin ((D).boundaryCount c)) : 0 ≤ A c i := by
    unfold A inheritedCutLengths
    cases (Fintype.equivFin ((D).Boundary c)).symm i with
    | inl j => exact carrier_lengths_nonnegative (a + m) (fun _ : Fin 1 => L) (fun _ => hL) j.val
    | inr j => exact (x.property j.val.1).le
  have hFinite (c : Fin 2) := G.finite_volume 0 ((D).boundaryCount c) (A c) (hs c) (hN c)
  let μ (c : Fin 2) := G.wpMeasure 0 ((D).boundaryCount c) (A c)
  let _ (c : Fin 2) : IsFiniteMeasure (μ c) := ⟨lt_top_iff_ne_top.mpr (hFinite c)⟩
  have hMass (c : Fin 2) : μ c univ = ENNReal.ofReal
      (wpVolume G 0 ((D).boundaryCount c)
        (inheritedCutLengths (D) c extL (fun _ => x.val 0))) := by
    have he : (fun _ : Fin 1 => x.val 0) = x.val :=
      funext fun i => congrArg x.val (Subsingleton.elim _ _)
    rw [he,wpVolume,ENNReal.ofReal_toReal (hFinite c)]
  change (Measure.pi μ) univ * ENNReal.ofReal (x.val 0) = _
  rw [Measure.pi_univ,Fin.prod_univ_two,hMass,hMass,
    positive_cap_zero_allocation G I hI L (x.val 0) (x.property 0).le h0 (hs 0),
    positive_cap_one_allocation G I hI L (x.val 0) hL.le (x.property 0).le h1 (hs 1),
    mul_comm (ENNReal.ofReal _),ENNReal.ofReal_mul' (x.property 0).le,
    ENNReal.ofReal_mul (by unfold wpVolume; exact ENNReal.toReal_nonneg)]

set_option maxHeartbeats 1500000 in
-- Reindex the original labelled two-component cut and its two fixed WP measures.
include hI hcard ha hm hL in
theorem exists_actual_positive_cap_orbit_integral (hg : Stable 0 (a + m + 1))
    (l : SL2Lift (Deck (W₀.typeData _ _ hg).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    let S := W₀.typeData _ _ hg
    let R := S.reference
    let P := S.referencePeripheral
    let h₀ := carrier_lengths_nonnegative (a + m) (fun _ : Fin 1 => L) (fun _ => hL)
    let ν := (Slices.typeSource _ _ hg).family.measure extL h₀
    ∃ (E : ReferencePants R P 0) (kept : Fin 1 ↪ Fin (pantsDimension 0 (a + m + 1))),
      (let κ := (actualReferencePantsCut R l P E).classes ∘ kept
       let F := actualReferencePantsCut R l P E
       Nonempty ((cutData l.group κ (F.injective.comp kept.injective)
         (fun i => F.simple (kept i)) (fun i j h => F.disjoint (kept i) (kept j)
           (kept.injective.ne h))
         (actual_reference_native_finite_area R l)
         (peripheralCuspClassEquiv R.val l P)).Isomorphism (D))) ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f →
        let test := referenceOrbitLengthTest (L:=extL) S.markingGroup (E.axis (kept 0)).deck f
        Measurable test ∧
        (∫⁻ z, test z ∂ν) = ∫⁻ t in Ioi (0:ℝ), f t * testMass t := by
  classical
  have hc' : 2 ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  have hs := capCut_stable I (by omega) hc'
  have hIndex := sphere_one_edge_orientation_index (D) (capCut_connected I) (capCut_euler I) hs
  have hN := carrier_lengths_nonnegative (a + m) (fun _ : Fin 1 => L) (fun _ => hL)
  let b : LengthFace (a + m + 1) {i | (extL) i = 0} :=
    ⟨extL,fun i => ⟨fun h => h,fun h => lt_of_le_of_ne (hN i) (Ne.symm h)⟩⟩
  obtain ⟨E,j,hCut,hOrbit⟩ := exists_positive_singleton_orbit_integral W₀ Slices (D) hs hg
    (capCut_connected I) (capCut_euler I) l b
  refine ⟨E,j,hCut,fun f hf => ?_⟩
  obtain ⟨hTest,hEq⟩ := hOrbit f hf
  rw [hIndex,Nat.cast_one,one_mul] at hEq
  refine ⟨hTest,hEq.trans ?_⟩
  let T (t : ℝ) := f t * testMass t
  let U := {x : Fin 1 → ℝ | ∀ i, 0 < x i}
  have hu : U = {x : Fin 1 → ℝ | 0 < x 0} := by
    ext x
    exact ⟨fun h => h 0,fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  have hU : MeasurableSet U := by
    rw [hu]
    exact measurableSet_lt measurable_const (measurable_pi_apply 0)
  calc
    _ = ∫⁻ x : PositiveLengths 1, T (x.val 0) ∂positiveLengthMeasure := by
      apply lintegral_congr
      intro x
      exact congrArg (fun v => f (x.val 0) * v)
        (positive_cap_fibre_scalar (G:=G) I hI hcard ha hm L hL x)
    _ = ∫⁻ x : Fin 1 → ℝ in U, T (x 0) :=
      lintegral_subtype_comap hU (fun x => T (x 0))
    _ = _ := by
      let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
      have h :=
        (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).symm.setLIntegral_comp_preimage_emb
          e.symm.measurableEmbedding (fun x : Fin 1 → ℝ => T (x 0)) U
      rw [hu] at h ⊢
      exact h.symm

end WP.V5.GenuineChildCut
