import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOuterFermiParallelPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInverseFermiFrame
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The opposite original Fermi side is placed by reversing the deck
orientation and the written period of the same actual original lift. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem original_closedLoop_reverse_simple {X : Type*} [TopologicalSpace X]
    (f : ClosedLoop X) (hf : f.Simple) : f.reverse.Simple := by
  let flip (x : unitInterval) : unitInterval := ⟨1 - (x : ℝ),⟨sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩⟩
  have hRev (x : unitInterval) : f.reverse.map x = f.map (flip x) := rfl
  have hFlip : Injective flip := by
    intro x y h
    apply Subtype.ext
    have hVal : 1 - (x : ℝ) = 1 - (y : ℝ) := congrArg Subtype.val h
    linarith
  have hZero : flip 0 = 1 := by apply Subtype.ext; simp [flip]
  have hMem (x : unitInterval) (hx : x ∈ Ico (0 : unitInterval) 1) (h0 : x ≠ 0) :
      flip x ∈ Ico (0 : unitInterval) 1 := by
    have hx₀ : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (fun he => h0 (Subtype.ext he.symm))
    exact ⟨sub_nonneg.mpr x.property.2,sub_lt_self _ hx₀⟩
  intro x hx y hy he
  rw [hRev,hRev] at he
  by_cases hx₀ : x = 0
  · by_cases hy₀ : y = 0
    · exact hx₀.trans hy₀.symm
    have he' : f.map 0 = f.map (flip y) := f.closed.trans (by simpa only [hx₀,hZero] using he)
    have h := hf ⟨le_rfl,show (0 : ℝ) < 1 from zero_lt_one⟩ (hMem y hy hy₀) he'
    have hf₁ : flip y = 0 := h.symm
    have hy₁ : y = 1 := by
      apply Subtype.ext
      have heV : 1 - (y : ℝ) = 0 := congrArg Subtype.val hf₁
      change (y : ℝ) = 1
      linarith only [heV]
    exact False.elim (hy.2.ne hy₁)
  by_cases hy₀ : y = 0
  · have he' : f.map (flip x) = f.map 0 := (by simpa only [hy₀,hZero] using he : f.map (flip x) = f.map 1).trans f.closed.symm
    have h := hf (hMem x hx hx₀) ⟨le_rfl,show (0 : ℝ) < 1 from zero_lt_one⟩ he'
    have hx₁ : x = 1 := by
      apply Subtype.ext
      have heV : 1 - (x : ℝ) = 0 := congrArg Subtype.val h
      change (x : ℝ) = 1
      linarith only [heV]
    exact False.elim (hx.2.ne hx₁)
  exact hFlip (hf (hMem x hx hx₀) (hMem y hy hy₀) he)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- With the inverse written cyclic chart for the inner side, place the
entire original Fermi contour on the prescribed parallel, recovering its
old orientation, deck and exact original parameter at the endpoint. -/
theorem exists_actual_original_inner_fermi_parallel_placement {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hγ' : 2 < |Matrix.trace ((γ⁻¹ : Γ) : SL(2, ℝ)).val|) (R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun x => (q x : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers ((γ⁻¹ : Γ) : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr (γ⁻¹ : Γ).property)
    let e := original_fermi_jordan_rendering (γ⁻¹ : Γ) hγ'
    let render (w : ℝ → ℍ) (t : ℝ) := (e (πK (w t))).val
    let B (w : ℝ → ℍ) := (fun x : OrbitSurface K => (e x).val) ⁻¹'
      (closedRegion (range (render w)) \ ball 0 (Real.exp (-R)))
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      B q ⊆ V → (∀ i, Disjoint (fixed i).trace (p '' B q)) →
      IsJordanCurve (range (render q)) → (0 : Plane) ∈ inside (range (render q)) →
      (∀ t, Real.exp (-R) < ‖render q t‖) →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
        ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  let K := Subgroup.zpowers ((γ⁻¹ : Γ) : SL(2, ℝ))
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr (γ⁻¹ : Γ).property)
  let e := original_fermi_jordan_rendering (γ⁻¹ : Γ) hγ'
  let c (x : OrbitSurface K) := (e x).val
  let render (w : ℝ → ℍ) (t : ℝ) := c (πK (w t))
  let B (w : ℝ → ℍ) := c ⁻¹' (closedRegion (range (render w)) \ ball 0 (Real.exp (-R)))
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hInj hInside hB hProtect hJ hOrigin hOuter
  let q' (t : ℝ) := q (-t)
  have hq' : ContDiff ℝ ∞ (fun t => (q' t : ℂ)) := hq.comp contDiff_neg
  have hReg' (t : ℝ) : deriv (fun x => (q' x : ℂ)) t ≠ 0 := by
    change deriv (fun x => (q (-x) : ℂ)) t ≠ 0
    rw [deriv_comp_neg (f := fun x : ℝ => (q x : ℂ)),neg_ne_zero]
    exact hReg (-t)
  have hDeck' (t : ℝ) : q' (t+1) = γ⁻¹ • q' t := by
    have he := hDeck (-(t+1))
    have hx : -(t+1)+1 = -t := by ring
    rw [hx] at he
    change q (-(t+1)) = γ⁻¹ • q (-t)
    rw [he,inv_smul_smul]
  have hProj' (t : unitInterval) : π (q' t.val) = f.reverse.map t := by
    let t' : unitInterval := ⟨1-t.val,⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩⟩
    have he : q t'.val = γ • q' t.val := by
      change q (1-t.val) = γ • q (-t.val)
      simpa only [sub_eq_add_neg,add_comm] using hDeck (-t.val)
    calc
      π (q' t.val) = π (q t'.val) := ((congrArg π he).trans (OrbitSurface.projection_smul Γ γ (q' t.val))).symm
      _ = f.reverse.map t := hProj t'
  have hf' : f.reverse.Simple := original_closedLoop_reverse_simple f hf
  have hSimple' : InjOn (π ∘ q') (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    let x' : unitInterval := ⟨x,⟨hx.1,hx.2.le⟩⟩
    let y' : unitInterval := ⟨y,⟨hy.1,hy.2.le⟩⟩
    exact congrArg Subtype.val (hf' (show x' ∈ Ico 0 1 from hx) (show y' ∈ Ico 0 1 from hy)
      ((hProj' x').symm.trans (he.trans (hProj' y'))))
  have hRange : range (render q') = range (render q) := by
    ext y
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨-t,rfl⟩,by rintro ⟨t,rfl⟩; exact ⟨-t,by simp [render,q']⟩⟩
  have hB' : B q' = B q := by change c ⁻¹' (closedRegion (range (render q')) \ _) = _; rw [hRange]
  have hSubset' : B q' ⊆ V := by rw [hB']; exact hB
  have hProtect' (i : ι) : Disjoint (fixed i).trace (p '' B q') := by rw [hB']; exact hProtect i
  obtain ⟨M,w',hMove',_,_,_,_,hTerminal,hFix⟩ := exists_actual_original_outer_fermi_parallel_placement Δ F z hz
    γ⁻¹ hγ' (-R) f.reverse hf' q' hq' hReg' hProj' hSimple' hDeck' fixed hNonNull
    V hV hInj hInside hSubset' hProtect' (hRange.symm ▸ hJ) (hRange.symm ▸ hOrigin)
    (fun t => hOuter (-t))
  let w (t : ℝ) := M.coverLift (1,q t)
  have hWDeck (t : ℝ) : w (t+1) = γ • w t := by
    change M.coverLift (1,q (t+1)) = _
    rw [hDeck,M.coverLift_smul]
  obtain ⟨hw,hwr,hwi⟩ := M.regular_endpoint_coverLift q hq hReg
  have hW (t : ℝ) : w t = w' (-t) := by simpa only [w,q',neg_neg] using (hMove' (-t)).symm
  have hRangeW : range w = range w' := by
    ext y
    exact ⟨by rintro ⟨t,rfl⟩; exact ⟨-t,(hW t).symm⟩,
      by rintro ⟨t,rfl⟩; exact ⟨-t,by simpa only [neg_neg] using hW (-t)⟩⟩
  exact ⟨M,w,fun _ => rfl,hWDeck,hw,hwr,hwi _ hSimple,
    hRangeW.trans (hTerminal.trans (original_fermi_parallel_range_of_inverse_deck (γ : SL(2, ℝ)) hγ hγ' R)),hFix⟩

end WP.Spectral.RelativeGeodesic
