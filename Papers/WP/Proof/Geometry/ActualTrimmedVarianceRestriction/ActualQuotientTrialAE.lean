import Papers.WP.Proof.Geometry.ActualTrimmedVarianceRestriction.ActualTrimmedBoundaryNull

/-! Genuine actual quotient a.e. equality follows from the proved trimmed
boundary nullity and actual canonical-area transport through the original
fundamental domain. No selector or a.e.-preservation field is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_domain_fundamental_measurePreserving (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (C : Set ℍ)
    (hInv : Invariant Gamma C) (hc : IsClosed C) (base : C) :
    MeasurePreserving (projection Gamma C base)
      (volume.restrict (OrbitSurface.fundamentalDomain Gamma ∩ C)) (canonicalArea Gamma C) := by
  have hmp := actual_domain_projection_injective_piece Gamma C hInv hc base
    ((OrbitSurface.measurable_fundamentalDomain Gamma).inter hc.measurableSet)
    inter_subset_right ((OrbitSurface.injOn_fundamentalDomain Gamma).mono inter_subset_left)
  have himage : projection Gamma C base '' (OrbitSurface.fundamentalDomain Gamma ∩ C) =
      univ := by
    apply eq_univ_of_forall
    intro q
    obtain ⟨x, hx, he⟩ := q.property
    obtain ⟨gamma, hgamma, _⟩ := OrbitSurface.fundamentalDomain_existsUnique Gamma x
    have hxC := hInv gamma x hx
    refine ⟨gamma • x, ⟨hgamma, hxC⟩, Subtype.ext ?_⟩
    rw [projection_val_of_mem Gamma C base _ hxC, OrbitSurface.projection_smul]
    exact he
  simpa only [himage, Measure.restrict_univ] using hmp

theorem ae_eq_of_measurePreserving_comp {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {mu : Measure X} {nu : Measure Y} {q : X → Y}
    (hq : MeasurePreserving q mu nu) {f g : Y → ℂ}
    (hf : AEMeasurable f nu) (hg : AEMeasurable g nu)
    (heq : (fun x => f (q x)) =ᵐ[mu] (fun x => g (q x))) : f =ᵐ[nu] g := by
  have hm : AEMeasurable (fun y => ENNReal.ofReal ‖f y - g y‖) nu :=
    (hf.sub hg).norm.ennreal_ofReal
  have hle := lintegral_map_le (μ := mu) (fun y => ENNReal.ofReal ‖f y - g y‖)
    hq.measurable.aemeasurable
  rw [hq.map_eq] at hle
  have hzero : (∫⁻ x, ENNReal.ofReal ‖f (q x) - g (q x)‖ ∂mu) = 0 := by
    have hfun : (fun x => ENNReal.ofReal ‖f (q x) - g (q x)‖) =ᵐ[mu] 0 := by
      filter_upwards [heq] with x hx
      simp only [hx, sub_self, norm_zero, ENNReal.ofReal_zero, Pi.zero_apply]
    exact (lintegral_congr_ae hfun).trans (lintegral_zero)
  have hval := (lintegral_eq_zero_iff' hm).mp (le_antisymm (hle.trans_eq hzero) bot_le)
  filter_upwards [hval] with y hy
  simpa only [Pi.zero_apply, ENNReal.ofReal_eq_zero, norm_le_zero_iff, sub_eq_zero] using hy

theorem actual_quotient_trial_eq_ae (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hU : MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (hEq : EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) U)
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
      (planeInterior (actualTrimmedPieceDomain Gamma F z b))) :
    U ∘ actualTrimmedPieceInclusion Gamma F z b =ᵐ[
      canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)] u := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let Cb := actualTrimmedPieceDomain Gamma F z b
  let hI := pieceDomain_interior_nonempty Gamma F z hz
  let hIb := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
  have hmp := actual_domain_fundamental_measurePreserving K Cb
    (actualTrimmedPieceDomain_invariant Gamma F z b)
    (actualTrimmedPieceDomain_closed Gamma F z b) (basePoint Cb hIb)
  have hUp : MemLp (U ∘ actualTrimmedPieceInclusion Gamma F z b) 2 (canonicalArea K Cb) :=
    actual_original_mask_L2_pullback Gamma F z b U (hU.mono_measure Measure.restrict_le_self)
  apply ae_eq_of_measurePreserving_comp hmp hUp.aestronglyMeasurable.aemeasurable
    hu.aestronglyMeasurable.aemeasurable
  filter_upwards [ae_restrict_of_ae
    (actual_trimmed_piece_interior_ae Gamma F hs hd z hz b hb hsmall),
    ae_restrict_mem ((OrbitSurface.measurable_fundamentalDomain K).inter
      (actualTrimmedPieceDomain_closed Gamma F z b).measurableSet)] with x hx hmem
  have hxi := hx hmem.2
  have hp : (x.re, x.im) ∈ planeInterior Cb := by
    refine ⟨x.im_pos, ?_⟩
    convert hxi using 1
    exact UpperHalfPlane.ext (Complex.eta _)
  have he := hEq hp
  rw [domainPlaneLift_coords, domainPlaneLift_coords] at he
  change U (actualTrimmedPieceInclusion Gamma F z b
    (projection K Cb (basePoint Cb hIb) x)) = _
  rw [actual_trimmed_projection_triangle Gamma F z b (basePoint C hI)
    (basePoint Cb hIb) x hmem.2]
  exact he

end WP.V5.Stage1.FermiCollar
