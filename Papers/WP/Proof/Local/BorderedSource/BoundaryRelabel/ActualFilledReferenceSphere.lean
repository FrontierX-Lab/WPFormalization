import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFourEndedInterior
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.Charts
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.FilledCapDiskGluing
import Papers.WP.Proof.Topology.ComplexPunctureBasis
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! The actual filled finite-area genus-zero reference is the sphere,
by its genuine finite-type interior and its finite original cusp disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Topology Metric
open scoped UpperHalfPlane MatrixGroups Manifold

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps CompleteFiniteType
open WP.Geometry.HyperbolicCompactCore
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal
open WP.Topology WP.Topology.StandardOrientable
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The genuine cofinite filling is compact because the true compact
core and the finitely many closed original cusp disks cover it. -/
theorem actual_cofinite_filling_compact
    (hf : OrbitSurface.area Δ univ ≠ ⊤) : CompactSpace (FilledPoint Δ) := by
  let d : ℝ := 1/16
  have hd : 0 < d := by norm_num [d]
  have hSmall : d < fillCut := by norm_num [d,fillCut]
  let K := deepParabolicTruncation Δ d
  let Z := oldPoint Δ '' K
  let C := ParabolicCuspClass Δ
  let _ : Finite C := finite_parabolicCuspClass Δ hf
  let D (c : C) := unitClosedCenterDisk Δ c (cuspDiskRadius d) (cuspDiskRadius_pos d)
    (cuspDiskRadius_strictMono hd hSmall)
  have hZ : IsCompact Z :=
    (isCompact_deepParabolicTruncation Δ hf d hd).image (continuous_oldPoint Δ)
  obtain ⟨hCover,_,_⟩ := actual_filled_cap_glues_closed_depth_disks Δ univ d hd hSmall
    (fun _ => subset_univ _)
  have hUniv : (Z ∪ ⋃ i : C, range (D i) : Set (FilledPoint Δ)) = univ := by
    rw [← show oldPoint Δ '' univ ∪ AddedCenters Δ = univ by
      apply eq_univ_of_forall
      intro x
      cases x with
      | inl q => exact Or.inl ⟨q,mem_univ _,rfl⟩
      | inr c => exact Or.inr ⟨c,rfl⟩]
    simpa only [Z,K,D,univ_inter] using hCover.symm
  let _ : CompactSpace (ClosedParameterDisk 1) := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact {z : ℂ | ‖z‖ ≤ 1}
    simpa only [closedBall,dist_zero_right] using (isCompact_closedBall (0:ℂ) 1)
  have hDisks : IsCompact (⋃ i : C, range (D i)) := isCompact_iUnion (fun i =>
    isCompact_range (unitClosedCenterDisk_isClosedEmbedding Δ i _ _ _).continuous)
  exact isCompact_univ_iff.mp (hUniv ▸ hZ.union hDisks)

/-- The original stereographic coordinates give a complex chart
around every point on the finite-type sphere. -/
theorem sphere_has_complex_chart (p : SphereRepresentative) :
    ∃ e : OpenPartialHomeomorph SphereRepresentative ℂ, p ∈ e.source := by
  let q : SphereRepresentative := ⟨-p.val,by
    have h : ‖p.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using p.property
    simpa only [mem_sphere,dist_zero_right,norm_neg] using h⟩
  have hpq : p ≠ q := by
    intro h
    have he : p.val = -p.val := congrArg Subtype.val h
    have hz : (2 : ℝ) • p.val = 0 := by
      rw [two_smul]
      calc p.val+p.val = -p.val+p.val := congrArg (fun z => z+p.val) he
        _ = 0 := neg_add_cancel _
    have hZero : p.val = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have hNorm : ‖p.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using p.property
    rw [hZero,norm_zero] at hNorm
    exact zero_ne_one hNorm
  let _ : Nonempty ({q}ᶜ : Set SphereRepresentative) := ⟨⟨p,hpq⟩⟩
  let j : OpenPartialHomeomorph ({q}ᶜ : Set SphereRepresentative) SphereRepresentative :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let e := j.symm.trans (sphereComplementPlane q).toOpenPartialHomeomorph
  refine ⟨e,?_⟩
  change p ∈ j.target ∧ j.symm p ∈ univ
  refine ⟨?_,mem_univ _⟩
  dsimp only [j]
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
  exact ⟨⟨p,hpq⟩,rfl⟩

/-- The original finite-type interior and the native cusp chart
compactification give the actual genus-zero filled sphere. Labels are
exactly the deleted finite punctures under the resulting homeomorphism. -/
theorem actual_positive_cusp_genus_zero_filled_sphere
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (hg : geometricGenus Δ hf = 0)
    (n : ℕ) (hN : cuspNumber Δ = n+1) :
    ∃ E : FilledPoint Δ ≃ₜ SphereRepresentative,
      E '' AddedCenters Δ = range (planarCapCenter (n+1) (Nat.succ_pos _)) := by
  let _ : CompactSpace (FilledPoint Δ) := actual_cofinite_filling_compact Δ hf
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  let A := AddedCenters Δ
  let B := range (planarCapCenter (n+1) (Nat.succ_pos _))
  have hAf : A.Finite := finite_range _
  have hBf : B.Finite := finite_range _
  have hA : ConnectedPunctureBasis A := connectedPunctureBasis_of_complex_charts hAf
    (fun a _ => ⟨chartAt ℂ a,mem_chart_source ℂ a⟩)
  have hB : ConnectedPunctureBasis B := connectedPunctureBasis_of_complex_charts hBf
    (fun a _ => sphere_has_complex_chart a)
  let e₀ : OrbitSurface Δ ≃ₜ (Aᶜ : Set (FilledPoint Δ)) :=
    (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      change range (oldPoint Δ) = (AddedCenters Δ)ᶜ
      rw [addedCenters_eq_compl_old,compl_compl]))
  have ⟨e₁⟩ : Nonempty (OrbitSurface Δ ≃ₜ finiteTypeModel 0 (n+1)) := by
    rw [← hg,← hN]
    exact ⟨finiteTypeHomeomorph Δ hf⟩
  let e₂ : finiteTypeModel 0 (n+1) ≃ₜ (Bᶜ : Set SphereRepresentative) :=
    stockPlanarInteriorSphere (n+1) (Nat.succ_pos _)
  obtain ⟨E,_,hMarks⟩ := homeomorph_extending_finite_punctures hAf hBf hA hB
    (e₀.symm.trans (e₁.trans e₂))
  exact ⟨E,hMarks⟩

/-- The exact original reference punctured at a specified cusp is the
plane, without a capping interface or a separately chosen filled model. -/
theorem actual_reference_punctured_filling_plane
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P 0) (i : Fin (n+1)) :
    Nonempty ({p : FilledPoint l.group // p ≠
      newPoint l.group (peripheralCuspClassEquiv R.val l P i)} ≃ₜ ℂ) := by
  let hf := WP.V5.Local.MarkedReference.actual_reference_native_finite_area R l
  have hg := WP.V5.Local.MarkedReference.actual_reference_geometricGenus R l hf P D
  obtain ⟨E,_⟩ := actual_positive_cusp_genus_zero_filled_sphere l.group hf hg n
    (actual_cuspClass_card R.val l P)
  let q := newPoint l.group (peripheralCuspClassEquiv R.val l P i)
  let J : {p : FilledPoint l.group // p ≠ q} ≃ₜ ({E q}ᶜ : Set SphereRepresentative) :=
    E.subtype (fun p => by
      change p ≠ q ↔ E p ≠ E q
      exact (not_congr (show E p = E q ↔ p = q from E.injective.eq_iff)).symm)
  exact ⟨J.trans (sphereComplementPlane (E q))⟩

#print axioms actual_cofinite_filling_compact
#print axioms actual_positive_cusp_genus_zero_filled_sphere
#print axioms actual_reference_punctured_filling_plane

end WP.V5.Local.BorderedSource
