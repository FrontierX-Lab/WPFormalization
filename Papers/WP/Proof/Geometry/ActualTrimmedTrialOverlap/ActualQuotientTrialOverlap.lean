import Papers.WP.Proof.Geometry.ActualTrimmedTrialOverlap.ActualLocalTrialOverlap
import Papers.WP.Proof.Geometry.ActualTrimmedTrialOverlap.ActualTrimmedProjectionOverlap
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualTrimmedInteriorNonempty

/-! The actual disjoint-band trial recovers the original quotient function
on the ENTIRE literal trimmed interior. Orbit equality transports the actual
interior point into the selected band, where the physical strict-radius proof
forces the original outer-value formula. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_glued_trial_lift_eq_on_trimmed_interior (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ) :
    let K := pieceGroup Gamma F z
    let C := pieceDomain Gamma F z
    let Cb := actualTrimmedPieceDomain Gamma F z b
    let hIb := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
    let B := ConnectedComponents (boundary K C)
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
    let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    let f := fun k : B => (domainPlaneLift K Cb hIb u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)
    let base : C := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
    ∀ (lo hi : B → ℝ) (v : B → Plane → ℂ),
      (∀ k, (e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ C) →
      (∀ k, (lo k = 0 ∧ hi k = R k + 1 ∧ ∀ p : Plane, R k < p.1 → v k p = f k p) ∨
        (lo k = -(R k + 1) ∧ hi k = 0 ∧ ∀ p : Plane, p.1 < -R k → v k p = f k p)) →
      (∀ k p, p.1 ∈ Icc (lo k) (hi k) → U (projection K C base ((e k).symm p)) = v k p) →
      (∀ p, (∀ k, actualTrimmedPieceInclusion Gamma F z b p ∉
          projection K C base '' ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)))) →
        U (actualTrimmedPieceInclusion Gamma F z b p) = u p) →
      EqOn (domainPlaneLift K C (pieceDomain_interior_nonempty Gamma F z hz) U)
        (domainPlaneLift K Cb hIb u) (planeInterior Cb) := by
  dsimp only
  intro lo hi v hfull hside hband hout p hp
  rcases hp with ⟨hupper, hx⟩
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let Cb := actualTrimmedPieceDomain Gamma F z b
  let hIb := actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall
  let B := ConnectedComponents (boundary K C)
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  let f := fun k : B => (domainPlaneLift K Cb hIb u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)
  let base : C := ⟨z, subset_closure (mem_cutComponent Gamma F z hz)⟩
  let baseb := basePoint Cb hIb
  let x : ℍ := ⟨⟨p.1, p.2⟩, hupper⟩
  let qb := projection K Cb baseb x
  let q := projection K C base x
  have hxb : x ∈ Cb := interior_subset hx
  have hxc : x ∈ C := actualTrimmedPieceDomain_subset Gamma F z b hxb
  have htriangle : actualTrimmedPieceInclusion Gamma F z b qb = q :=
    actual_trimmed_projection_triangle Gamma F z b base baseb x hxb
  have hbase : projection K C (basePoint C (pieceDomain_interior_nonempty Gamma F z hz)) x = q := by
    apply Subtype.ext
    rw [projection_val_of_mem _ _ _ x hxc, projection_val_of_mem _ _ _ x hxc]
  change domainPlaneLift K C (pieceDomain_interior_nonempty Gamma F z hz) U (x.re, x.im) =
    domainPlaneLift K Cb hIb u (x.re, x.im)
  rw [domainPlaneLift_coords, domainPlaneLift_coords, hbase]
  change U q = u qb
  by_cases hex : ∃ k : B, q ∈ projection K C base ''
      ((e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)))
  · obtain ⟨k, _, ⟨t, ht, rfl⟩, he⟩ := hex
    have hyt : (e k).symm t ∈ C := hfull k ⟨t, ht, rfl⟩
    have horbit : OrbitSurface.projection K ((e k).symm t) = OrbitSurface.projection K x := by
      have h := congrArg (fun r : Space K C => r.val) he
      rw [projection_val_of_mem _ _ _ _ hyt, projection_val_of_mem _ _ _ x hxc] at h
      exact h
    obtain ⟨hyb, hproj⟩ := actual_trimmed_interior_projection_transport Gamma F z b baseb
      x ((e k).symm t) hx horbit
    have hsame : v k t = f k t := actual_local_trial_eq_on_trimmed_interior Gamma F z
      (lift k).val.1.val (lift k).val.1.property (lift k).val.2 b
      (hb _ (lift k).val.1.property) (lo k) (hi k) (v k) (f k) (hside k) t ht.1 hyb
    have hf : f k t = u (projection K Cb baseb ((e k).symm t)) := by
      change ((domainPlaneLift K Cb hIb u ∘ moebiusPlane (A k)) ∘ fermiPlane (ell k)) t = _
      rw [actual_domain_Fermi_pullback_value]
      exact congrArg (fun Z : ℍ => u (projection K Cb baseb Z))
        (actualCutLiftFermiChart_symm_frame Gamma (lift k).val.1.val (lift k).val.2 t).symm
    calc
      U q = U (projection K C base ((e k).symm t)) := congrArg U he.symm
      _ = v k t := hband k t ht.1
      _ = f k t := hsame
      _ = u (projection K Cb baseb ((e k).symm t)) := hf
      _ = u qb := congrArg u hproj
  · rw [← htriangle]
    apply hout
    intro k hk
    exact hex ⟨k, htriangle ▸ hk⟩

end WP.V5.Stage1.FermiCollar
