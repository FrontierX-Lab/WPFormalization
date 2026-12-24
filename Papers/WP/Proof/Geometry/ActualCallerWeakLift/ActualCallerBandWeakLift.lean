import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.ActualGlobalQuotientTrial
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualCyclicLiftWeakGradient

/-! The genuine global caller quotient function has its ACTUAL weak gradient
on a chosen inward Fermi band. This uses the original pointwise band formula,
the genuine inverse chart and the already approved local coordinate theorem;
no smooth representative or local-gradient existence field is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_caller_band_weakGradient (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (c : Classes.Primitive Gamma) (delta : Gamma)
    (base : pieceDomain Gamma F z) (lo hi : ℝ)
    (hsub : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z)
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (v dx dy : Plane → ℂ) (hw : WeakGradientOn (openCylinder lo hi) v dx dy)
    (hvalue : ∀ p : Plane, p.1 ∈ Icc lo hi →
      U (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base
        ((actualCutLiftFermiChart Gamma c delta).symm p)) = v p) :
    let ell := Classes.length Gamma c
    let A := actualCutLiftFrame Gamma c delta
    WeakGradientOn (framedOpenSet A (physicalFermiStrip ell lo hi))
      (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) U)
      (moebiusWeakGradientX A (fermiWeakGradientX ell dx dy) (fermiWeakGradientY ell dx dy))
      (moebiusWeakGradientY A (fermiWeakGradientX ell dx dy) (fermiWeakGradientY ell dx dy)) := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let hI := pieceDomain_interior_nonempty Gamma F z hz
  let ell := Classes.length Gamma c
  let A := actualCutLiftFrame Gamma c delta
  let e := actualCutLiftFermiChart Gamma c delta
  have hell : ell ≠ 0 := (Classes.length_pos Gamma c).ne'
  have hf := actual_fermi_weakGradient_transport ell lo hi hell v dx dy hw
  have hm := actual_moebius_weakGradient_transport A
    (isOpen_physicalFermiStrip ell lo hi) inter_subset_left (v ∘ physicalFermiInverse ell)
    (fermiWeakGradientX ell dx dy) (fermiWeakGradientY ell dx dy) hf
  apply weakGradientOn_congr_function
    (isOpen_framedOpenSet A (isOpen_physicalFermiStrip ell lo hi)).measurableSet ?_ hm
  intro p hp
  let Z : ℍ := ⟨⟨p.1, p.2⟩, hp.1⟩
  let t := physicalFermiInverse ell (moebiusPlane A⁻¹ p)
  have ht : t ∈ openCylinder lo hi := physicalFermiInverse_maps_strip ell lo hi hp.2
  have htclosed : t.1 ∈ Icc lo hi := ⟨ht.1.le, ht.2.le⟩
  have he : e.symm t = Z := by
    have hpair : ((e.symm t).re, (e.symm t).im) = (Z.re, Z.im) := by
      rw [actualCutLiftFermiChart_symm_frame]
      rw [← moebiusPlane_actual]
      change moebiusPlane A (fermiPlane ell t) = p
      rw [fermiPlane_physicalFermiInverse ell hell _ hp.2.1,
        moebiusPlane_inv_right A p hp.1]
    exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair))
  have hZ : Z ∈ C := he ▸ hsub ⟨t, ⟨htclosed, mem_univ _⟩, rfl⟩
  have hproj : projection K C (basePoint C hI) Z = projection K C base (e.symm t) := by
    apply Subtype.ext
    rw [projection_val_of_mem _ _ _ _ hZ,
      projection_val_of_mem _ _ _ _ (hsub ⟨t, ⟨htclosed, mem_univ _⟩, rfl⟩), he]
  change v t = domainPlaneLift K C hI U (Z.re, Z.im)
  rw [domainPlaneLift_coords, hproj]
  exact (hvalue t htclosed).symm

end WP.V5.Stage1.FermiCollar
