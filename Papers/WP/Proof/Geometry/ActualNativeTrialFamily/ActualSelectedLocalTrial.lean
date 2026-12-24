import Papers.WP.Proof.Geometry.ActualWeakInwardReflection.OriginalNegativeWeakExtension
import Papers.WP.Proof.Geometry.ActualNativeTrialFamily.PeriodizedCellEnergyEquality
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualTrimmedInteriorNonempty

/-! A genuine selected outer cell of one physical boundary supplies its
actual weak-H1 trial. The bound retains THREE times this EXACT outer-cell
energy, so simultaneous extension does not acquire a boundary-count factor. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_selected_local_weak_H1_extension (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (k : ConnectedComponents (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (b : ℝ) (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (loOuter hiOuter : ℝ)
    (hside : let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
      let R := physicalTrimmingRadius ell b
      (loOuter = R ∧ hiOuter = R + 1) ∨
        (loOuter = -(R + 1) ∧ hiOuter = -R))
    (hinside : let i := boundaryComponentLift Gamma F hs hd z hz k
      (actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm ''
        (Ioo loOuter hiOuter ×ˢ (univ : Set ℝ)) ⊆
          interior (actualTrimmedPieceDomain Gamma F z b))
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior (actualTrimmedPieceDomain Gamma F z b))
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
          gx gy)
    (hE : domainGradientEnergy (pieceGroup Gamma F z)
      (actualTrimmedPieceDomain Gamma F z b) gx gy < ⊤) :
    let i := boundaryComponentLift Gamma F hs hd z hz k
    let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
    let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
    let R := physicalTrimmingRadius ell b
    let f := (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
      (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u ∘
        moebiusPlane A) ∘ fermiPlane ell
    ∃ lo hi : ℝ, ∃ v dx dy : Plane → ℂ,
      (e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) ∧
      ((lo = 0 ∧ hi = R + 1 ∧ ∀ p : Plane, R < p.1 → v p = f p) ∨
        (lo = -(R + 1) ∧ hi = 0 ∧ ∀ p : Plane, p.1 < -R → v p = f p)) ∧
      WeakGradientOn (openCylinder lo hi) v dx dy ∧ cylinderPeriodic v ∧
      MemLp v 2 (modeCellMeasure lo hi) ∧
      Integrable (cylinderWeakPhysicalDensity ell dx dy) (modeCellMeasure lo hi) ∧
      Integrable (cylinderWeakPhysicalDensity ell
        (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy))
        (modeCellMeasure loOuter hiOuter) ∧
      ((∫ p, cylinderWeakPhysicalDensity ell dx dy p ∂modeCellMeasure lo hi) ≤
        3 * ∫ p, cylinderWeakPhysicalDensity ell
          (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy) p
          ∂modeCellMeasure loOuter hiOuter) ∧
      Ioo loOuter hiOuter ⊆ Ioo lo hi := by
  let i := boundaryComponentLift Gamma F hs hd z hz k
  let e := actualCutLiftFermiChart Gamma i.val.1.val i.val.2
  let A := actualCutLiftFrame Gamma i.val.1.val i.val.2
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz k
  let R := physicalTrimmingRadius ell b
  let C := actualTrimmedPieceDomain Gamma F z b
  let hI := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
  let f := (domainPlaneLift (pieceGroup Gamma F z) C hI u ∘ moebiusPlane A) ∘ fermiPlane ell
  let Gx := framedFermiWeakGradientX A ell gx gy
  let Gy := framedFermiWeakGradientY A ell gx gy
  have hell : 0 < ell := finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k
  have hb' : ell < b := hb i.val.1.val i.val.1.property
  have hR : 0 < R := physicalTrimmingRadius_pos ell b hell hb'
  have hwide := physical_trimming_outer_unit_lt_standard ell b hell hb' hsmall
  have hsmall' : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹ := by
    rw [physical_trimming_circumference ell b hell hb'.le]
    exact hsmall
  have hcut (p : Plane) (hp : |p.1| < R + 1) (hn : p.1 ≠ 0) :
      e.symm p ∈ cutOpen Gamma F := by
    rw [actualCutLiftFermiChart_symm]
    apply (cutOpen_invariant Gamma F i.val.2 _).mpr
    exact actual_class_collar_side_mem_cutOpen Gamma F hs hd i.val.1.val
      i.val.1.property p (hp.trans hwide) hn
  have hlocal (lo hi : ℝ) (hlt : lo < hi)
      (hinside : e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ interior C)
      (hwidth : ∀ r ∈ Icc lo hi, |r| < Real.arsinh (1 / Real.sinh (ell / 2))) :
      ∃ qL qR : ℝ → ℂ,
        hasCylinderH1Traces lo hi f (cylinderWeakPeriodization Gx)
          (cylinderWeakPeriodization Gy) qL qR ∧
        Integrable (cylinderWeakPhysicalDensity ell Gx Gy) (modeCellMeasure lo hi) ∧
        (∫ p, cylinderWeakPhysicalDensity ell (cylinderWeakPeriodization Gx)
          (cylinderWeakPeriodization Gy) p ∂modeCellMeasure lo hi) =
            ∫ p, cylinderWeakPhysicalDensity ell Gx Gy p ∂modeCellMeasure lo hi := by
    obtain ⟨qL, qR, ht, hax, hay, hbudget⟩ := actual_child_domain_H1_traces Gamma F hs hd z hz
      i.val.1.val i.val.1.property i.val.2 i.property C
      (actualTrimmedPieceDomain_invariant Gamma F z b) (actualTrimmedPieceDomain_closed Gamma F z b)
      hI lo hi hlt hinside hwidth u hu gx gy hw hE
    obtain ⟨_hIp, hIr, heq⟩ := periodized_trace_energy_integrable_eq ell lo hi hell f Gx Gy
      qL qR ht hax hay _ hE hbudget
    exact ⟨qL, qR, ht, hIr, heq⟩
  have hfull (lo hi : ℝ) (hlt : lo < hi)
      (hcutS : e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F)
      (p : Plane) (hp : p ∈ Ioo lo hi ×ˢ (univ : Set ℝ))
      (hin : e.symm p ∈ interior C) :
      e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z := by
    have hpc : e.symm p ∈ cutComponent Gamma F z := by
      rw [← pieceDomain_interior_eq_component Gamma F z hz]
      exact interior_mono (actualTrimmedPieceDomain_subset Gamma F z b) hin
    exact (actual_Fermi_band_in_caller_piece Gamma F z e lo hi hlt hcutS
      (e.symm p) ⟨p, hp, rfl⟩ hpc).2
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hside
  · have hpos := hinside
    obtain ⟨qL, qR, ht, hIr, heq⟩ := hlocal R (R + 1) (by linarith) hpos (by
      intro r hr
      rw [abs_of_pos (by linarith [hr.1])]
      exact hr.2.trans_lt hwide)
    obtain ⟨v, dx, dy, hv, hpv, hmass, hsame, hInt, hEv⟩ :=
      original_weak_outer_H1_glued_extension ell R hell hR hsmall' f
        (cylinderWeakPeriodization Gx) (cylinderWeakPeriodization Gy) qL qR ht
    refine ⟨0, R + 1, v, dx, dy, ?_, Or.inl ⟨rfl, rfl, hsame⟩,
      hv, hpv, hmass, hInt, hIr, ?_, ?_⟩
    · have hcutS : e.symm '' (Ioo 0 (R + 1) ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F := by
        rintro x ⟨p, hp, rfl⟩
        apply hcut p
        · rw [abs_of_pos hp.1.1]
          exact hp.1.2
        · exact hp.1.1.ne'
      have hp : (R + 1 / 2, 0) ∈ Ioo (0 : ℝ) (R + 1) ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      have hin := hpos ⟨(R + 1 / 2, 0),
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩
      exact hfull 0 (R + 1) (by linarith) hcutS (R + 1 / 2, 0) hp hin
    · rw [heq] at hEv
      exact hEv
    · exact Ioo_subset_Ioo_left hR.le
  · have hneg := hinside
    obtain ⟨qL, qR, ht, hIr, heq⟩ := hlocal (-(R + 1)) (-R) (by linarith) hneg (by
      intro r hr
      rw [abs_of_neg (by linarith [hr.2])]
      exact (by linarith [hr.1] : -r ≤ R + 1).trans_lt hwide)
    obtain ⟨v, dx, dy, hv, hpv, hmass, hsame, hInt, hEv⟩ :=
      original_negative_weak_H1_glued_extension ell R hell hR hsmall' f
        (cylinderWeakPeriodization Gx) (cylinderWeakPeriodization Gy) qL qR ht
    refine ⟨-(R + 1), 0, v, dx, dy, ?_, Or.inr ⟨rfl, rfl, hsame⟩,
      hv, hpv, hmass, hInt, hIr, ?_, ?_⟩
    · have hcutS : e.symm '' (Ioo (-(R + 1)) 0 ×ˢ (univ : Set ℝ)) ⊆ cutOpen Gamma F := by
        rintro x ⟨p, hp, rfl⟩
        apply hcut p
        · rw [abs_of_neg hp.1.2]
          linarith [hp.1.1]
        · exact hp.1.2.ne
      have hp : (-R - 1 / 2, 0) ∈ Ioo (-(R + 1)) (0 : ℝ) ×ˢ (univ : Set ℝ) :=
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
      have hin := hneg ⟨(-R - 1 / 2, 0),
        ⟨⟨by linarith, by linarith⟩, mem_univ _⟩, rfl⟩
      exact hfull (-(R + 1)) 0 (by linarith) hcutS (-R - 1 / 2, 0) hp hin
    · rw [heq] at hEv
      exact hEv
    · exact Ioo_subset_Ioo_right (by linarith)


end WP.V5.Stage1.FermiCollar
