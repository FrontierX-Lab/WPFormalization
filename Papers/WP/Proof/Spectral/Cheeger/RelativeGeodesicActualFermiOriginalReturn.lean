import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualMeridianChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualChartedMeridianDeletion
import Mathlib.Algebra.Field.Periodic
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalRenderedMotion
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The literal actual Fermi cyclic cap selects both original lifted
arms and yields its physical cut motion and cyclic contact decrement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Function Metric Set Topology Schoenflies WP.Topology.PlanarCrosscutClosedCells
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private def original_interval_arc {X : Type*} [TopologicalSpace X] (q : ℝ → X) (hq : Continuous q)
    (a b : ℝ) : C(unitInterval,X) :=
  ⟨fun t => q (reparam a b t.val), hq.comp (continuous_reparam.comp continuous_subtype_val)⟩

@[simp] private theorem original_interval_arc_zero {X : Type*} [TopologicalSpace X] (q : ℝ → X)
    (hq : Continuous q) (a b : ℝ) : original_interval_arc q hq a b 0 = q a := by
  change q (reparam a b 0) = q a
  rw [reparam_zero]

@[simp] private theorem original_interval_arc_one {X : Type*} [TopologicalSpace X] (q : ℝ → X)
    (hq : Continuous q) (a b : ℝ) : original_interval_arc q hq a b 1 = q b := by
  change q (reparam a b 1) = q b
  rw [reparam_one]

private theorem original_interval_arc_reparam_mem (a b : ℝ) (t : unitInterval) :
    reparam a b t.val ∈ uIcc a b :=
  image_reparam_I.subset (mem_image_of_mem (reparam a b) t.property)

private theorem original_interval_arc_range {X : Type*} [TopologicalSpace X] (q : ℝ → X)
    (hq : Continuous q) (a b : ℝ) : range (original_interval_arc q hq a b) = q '' uIcc a b := by
  rw [← image_reparam_I, image_image]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

private theorem rendered_radial_tails_escape {J : Set Plane} (hJ : IsJordanCurve J)
    (h0 : (0 : Plane) ∉ closedRegion J) (q : ℝ → Plane) (hNorm : ∀ t, ‖q t‖ = Real.exp t) :
    ∀ r : ℝ, (∃ x ≤ r, q x ∉ closedRegion J) ∧ (∃ y ≥ r, q y ∉ closedRegion J) := by
  have hSep := jordan_curve_theorem hJ
  have hBound : Bornology.IsBounded (closedRegion J) := hJ.isCompact.isBounded.union hSep.isBounded_inside
  obtain ⟨M,hM⟩ := hBound.subset_closedBall (0 : Plane)
  have hOpen : IsOpen (closedRegion J)ᶜ := (isClosed_union_inside hSep).isOpen_compl
  obtain ⟨ε,hε,hεC⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds h0)
  intro r
  let x := min r (Real.log ε - 1)
  let y := max r (Real.log (max M 1) + 1)
  have hx : q x ∈ ball 0 ε := by
    rw [mem_ball,dist_zero_right,hNorm,← Real.exp_log hε,Real.exp_lt_exp]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hyPos : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hyM : M < Real.exp y := by
    apply (le_max_left M 1).trans_lt
    rw [← Real.exp_log hyPos,Real.exp_lt_exp]
    exact (by linarith : Real.log (max M 1) < Real.log (max M 1)+1).trans_le (le_max_right _ _)
  refine ⟨⟨x,min_le_left _ _,hεC hx⟩,⟨y,le_max_left _ _,?_⟩⟩
  intro h
  have hy := hM h
  rw [mem_closedBall,dist_zero_right,hNorm] at hy
  exact hyM.not_ge hy

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

private theorem periodic_deriv_of_constant_drift {g : ℝ → ℝ} {c : ℝ}
    (hDrift : ∀ x, g (x+1) = g x+c) : Periodic (deriv g) 1 := by
  intro t
  have hfun : (fun x => g (x+1)) = fun x => g x+c := funext hDrift
  calc
    deriv g (t+1) = deriv (fun x => g (x+1)) t := (deriv_comp_add_const g 1 t).symm
    _ = deriv g t := by rw [hfun,deriv_add_const]

include hz in
/-- An original non-null contour with more than one actual Fermi cyclic
contact has a compactly supported motion dropping two of the original
contacts in its own cyclic shell. The entire original family of already
positioned non-null curves is fixed. -/
theorem exists_actual_fermi_cyclic_deletion_retaining_original_outer_shell {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (s R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let fR (t : ℝ) := (e (πK (q t))).val
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let B := closedRegion (range fR) \ closedBall 0 (Real.exp R)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      ((fun x : OrbitSurface K => (e x).val) ⁻¹' B) ⊆ V →
      (∀ i, Disjoint (fixed i).trace (p '' ((fun x : OrbitSurface K => (e x).val) ⁻¹' B))) →
      IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
      (∀ (t : ℝ) (n : ℤ), (originalFermiSecantChart P (q t)).re = s+(n : ℝ)*translationLength (γ : SL(2, ℝ)) →
        deriv (fun x => (originalFermiSecantChart P (q x)).re) t ≠ 0) → S.Finite → 1 < S.ncard →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun y => (w y : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
        (∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x) ∧
        (∀ t, πK (w t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).ncard + 2 = S.ncard ∧
        (∀ (t : ℝ) (n : ℤ), (originalFermiSecantChart P (w t)).re = s+(n : ℝ)*translationLength (γ : SL(2, ℝ)) →
          deriv (fun x => (originalFermiSecantChart P (w x)).re) t ≠ 0) ∧
        let fR' (t : ℝ) := (e (πK (w t))).val
        let B' := (fun x : OrbitSurface K => (e x).val) ⁻¹' (closedRegion (range fR') \ closedBall 0 (Real.exp R))
        IsJordanCurve (range fR') ∧ (0 : Plane) ∈ inside (range fR') ∧ (∀ t, Real.exp R < ‖fR' t‖) ∧
        B' ⊆ V ∧ (∀ i, Disjoint (fixed i).trace (p '' B')) := by
  let P := conjugator γ hγ
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let πK := OrbitSurface.projection K
  let p := SubgroupLoops.inclusion K Γ hK
  let e := original_fermi_jordan_rendering γ hγ
  let c (x : ℍ) := (e (πK x)).val
  let fR (t : ℝ) := c (q t)
  let W (r : ℝ) := P • fermiPoint r s
  let ray (r : ℝ) := πK (W r)
  let m (r : ℝ) := c (W r)
  let B := closedRegion (range fR) \ closedBall 0 (Real.exp R)
  let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
  change ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) → _
  intro V hV hIV hVIn hShell hProtect hC hOrigin hOuter hTrans hFin hTwo
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  let γK : K := ⟨γ,Subgroup.mem_zpowers _⟩
  have hP (x : ℍ) : p (πK x) = π x := SubgroupLoops.inclusion_projection K Γ hK x
  have hCInj : Injective (fun x : OrbitSurface K => (e x).val) := Subtype.val_injective.comp e.injective
  have hPer : Periodic fR 1 := by
    intro t
    change (e (πK (q (t+1)))).val = (e (πK (q t))).val
    rw [hDeck]
    exact congrArg (fun x => (e x).val) (OrbitSurface.projection_smul K γK (q t))
  have hSimpleR : InjOn fR (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    exact hSimple hx hy ((hP _).symm.trans ((congrArg p (hCInj he)).trans (hP _)))
  obtain ⟨a,b,l,r,hab,hShort,hlr,hFeet,hCut,hJ,hBJ,hNoArc,hNoChord⟩ :=
    exists_actual_clean_original_fermi_radial_cap (γ : SL(2, ℝ)) hγ s R q hq hPer hSimpleR hC hOrigin hOuter hTrans hFin hTwo
  let J := fR '' Icc a b ∪ (m '' Icc l r)
  have hJ0 : (0 : Plane) ∉ closedRegion J := fun h => (hBJ h).2 (mem_closedBall_self (Real.exp_pos R).le)
  let u := if m l = fR a then l else r
  let v := if m l = fR a then r else l
  have hEnds : (u=l ∧ v=r) ∨ (u=r ∧ v=l) := by
    by_cases he : m l = fR a
    · exact Or.inl ⟨ite_eq_left he,ite_eq_left he⟩
    · exact Or.inr ⟨ite_eq_right he,ite_eq_right he⟩
  have huv : u ≠ v := by
    rcases hEnds with h | h
    · rw [h.1,h.2]; exact hlr.ne
    · rw [h.1,h.2]; exact hlr.ne'
  have hEqUV : uIcc u v = Icc l r := by
    rcases hEnds with h | h
    · rw [h.1,h.2,uIcc_of_le hlr.le]
    · rw [h.1,h.2,uIcc_comm,uIcc_of_le hlr.le]
  have hFu : m u = fR a := by
    dsimp only [u]
    split
    · exact ‹m l = fR a›
    · exact (hFeet.resolve_left fun h => ‹m l ≠ fR a› h.1).2
  have hFv : m v = fR b := by
    dsimp only [v]
    split
    · rcases hFeet with h | h
      · exact h.2
      · have hfAB := (original_periodic_curve_injOn_short fR hPer hSimpleR hShort) (left_mem_Icc.mpr hab.le)
          (right_mem_Icc.mpr hab.le) (‹m l = fR a›.symm.trans h.1)
        exact False.elim (hab.ne hfAB)
    · exact (hFeet.resolve_left fun h => ‹m l ≠ fR a› h.1).1
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff K (q a) (W u)).mp (hCInj hFu.symm)
  let δΓ : Γ := ⟨δ,hK δ.property⟩
  let w (t : ℝ) := δΓ • q t
  let g := δΓ*γ*δΓ⁻¹
  have hWA : w a = W u := hδ
  have hwK (t : ℝ) : πK (w t) = πK (q t) := OrbitSurface.projection_smul K δ (q t)
  have hwP (t : ℝ) : π (w t) = π (q t) := OrbitSurface.projection_smul Γ δΓ (q t)
  have hwR (t : ℝ) : c (w t) = fR t := congrArg (fun y => (e y).val) (hwK t)
  have hwDeck (t : ℝ) : w (t+1) = g • w t := by
    change δΓ • q (t+1) = (δΓ*γ*δΓ⁻¹) • (δΓ • q t)
    rw [hDeck,mul_smul,mul_smul,inv_smul_smul]
  obtain ⟨hw,hwReg⟩ := contDiff_regular_actual_mobius_lift (δΓ : SL(2, ℝ)) q hq hReg
  have hwCont : Continuous w := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hw.continuous
  have hwProj (t : unitInterval) : π (w t.val) = f.map t := (hwP t.val).trans (hProj t)
  have hwSimple : InjOn (π ∘ w) (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    exact hSimple hx hy ((hwP x).symm.trans (he.trans (hwP y)))
  have hWCont : Continuous W := by
    change Continuous fun r => P • fermiPoint r s
    exact (continuous_const_smul P).comp (fermiChart.symm.continuous.comp (continuous_id.prodMk continuous_const))
  let L := original_interval_arc w hwCont a b
  let R' := original_interval_arc W hWCont u v
  have hStart : L 0 = R' 0 := by simpa only [L,R',original_interval_arc_zero] using hWA
  have hLa (t : unitInterval) : c (L t) ∈ fR '' Icc a b := by
    change c (w (reparam a b t.val)) ∈ fR '' Icc a b
    have ht : reparam a b t.val ∈ Icc a b := (uIcc_of_le hab.le).subset (original_interval_arc_reparam_mem a b t)
    exact ⟨reparam a b t.val,ht,(hwR (reparam a b t.val)).symm⟩
  have hRb (t : unitInterval) : c (R' t) ∈ m '' Icc l r := by
    change c (W (reparam u v t.val)) ∈ m '' Icc l r
    exact ⟨reparam u v t.val,hEqUV.subset (original_interval_arc_reparam_mem u v t),rfl⟩
  have hEnd : c (L 1) = c (R' 1) := by simpa only [L,R',original_interval_arc_one,hwR] using hFv.symm
  have hInjL : Injective (c ∘ L) := by
    intro t t' he
    apply Subtype.ext
    apply reparam_injective hab.ne
    apply original_periodic_curve_injOn_short fR hPer hSimpleR hShort
    · exact (image_reparam_I.trans (uIcc_of_le hab.le)).subset (mem_image_of_mem (reparam a b) t.property)
    · exact (image_reparam_I.trans (uIcc_of_le hab.le)).subset (mem_image_of_mem (reparam a b) t'.property)
    · simpa only [Function.comp_apply,L,original_interval_arc,ContinuousMap.coe_mk,hwR] using he
  have hmInj : Injective m := hCInj.comp (actual_fermi_cyclic_meridian_isClosedEmbedding (γ : SL(2, ℝ)) hγ s).injective
  have hInjR : Injective (c ∘ R') := fun t t' he => Subtype.ext (reparam_injective huv (hmInj he))
  have hMeet (y : Plane) (hyL : y ∈ range (c ∘ L)) (hyR : y ∈ range (c ∘ R')) : y = c (L 0) ∨ y = c (L 1) := by
    obtain ⟨t,rfl⟩ := hyL
    obtain ⟨t',hEq⟩ := hyR
    change c (R' t') = c (L t) at hEq
    have hYR : c (L t) ∈ m '' Icc l r := by rw [← hEq]; exact hRb t'
    have hY : c (L t) ∈ ({fR a,fR b} : Set Plane) := hCut.inter_eq ▸
      ⟨hYR,image_subset_range _ _ (hLa t)⟩
    change c (L t) = c (L 0) ∨ c (L t) = c (L 1)
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,L,original_interval_arc_zero,original_interval_arc_one,hwR] using hY
  have hKV : (fun x : OrbitSurface K => (e x).val) ⁻¹' closedRegion J ⊆ V :=
    (preimage_mono hBJ).trans hShell
  have hTout : p '' ((fun x : OrbitSurface K => (e x).val) ⁻¹' closedRegion J) ⊆ interior (imageDomain Γ C) :=
    (image_mono hKV).trans hVIn
  obtain ⟨k,Ω,hSame,hFront,hKΩ,hΩ,hInj,hΩCut,hΩInside,hIproj,hΩFix⟩ :=
    exists_actual_cut_chart_of_rendered_clean_meridian Δ F z hz γ (0 : Plane) e J hJ hJ0 L R' hStart fixed hNonNull
      (hIV.mono hKV) hTout (fun i => (hProtect i).mono_right (image_mono (preimage_mono hBJ)))
      (fun t => Or.inl (hLa t)) (fun t => Or.inr (hRb t)) hEnd hInjL hInjR hMeet
  have hwFeet : (w a = W l ∧ w b = W r) ∨ (w a = W r ∧ w b = W l) := by
    have hWB : w b = W v := by simpa only [L,R',original_interval_arc_one] using hSame
    rcases hEnds with h | h
    · exact Or.inl ⟨h.1 ▸ hWA,h.2 ▸ hWB⟩
    · exact Or.inr ⟨h.1 ▸ hWA,h.2 ▸ hWB⟩
  have hFront' : frontier (k '' closedBall (0 : ℂ) 1) = w '' Icc a b ∪ W '' Icc l r := by
    rw [hFront]
    change range (original_interval_arc w hwCont a b) ∪ range (original_interval_arc W hWCont u v) = _
    rw [original_interval_arc_range,original_interval_arc_range,uIcc_of_le hab.le,hEqUV]
  have hValueOpen : IsLocalHomeomorph (Subtype.val : {x : Plane // x ≠ 0} → Plane) :=
    (isClosed_singleton.isOpen_compl : IsOpen ({(0 : Plane)} : Set Plane)ᶜ).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hRender : IsLocalHomeomorph c := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hValueOpen.isLocalHomeomorphOn.comp
      (e.isLocalHomeomorph.isLocalHomeomorphOn.comp
        (OrbitSurface.projection_isCoveringMap K).isLocalHomeomorph.isLocalHomeomorphOn
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
  have hBoundary : MapsTo c (frontier (k '' closedBall (0 : ℂ) 1)) J := by
    rw [hFront]
    rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact Or.inl (hLa t)
    · exact Or.inr (hRb t)
  have hInt := mapsTo_actual_rendered_jordan_inside_of_charted_disk k c hRender hJ hBoundary
  let A := k '' closedBall (0 : ℂ) 1
  have hAClosed : IsClosed A := ((isCompact_closedBall _ _).image k.continuous).isClosed
  have hAShape : MapsTo c A (closedRegion J) := by
    intro x hx
    by_cases he : x ∈ interior A
    · exact Or.inr (hInt he)
    · exact Or.inl (hBoundary ⟨subset_closure hx,he⟩)
  let Ω₀ := Ω ∩ (πK ⁻¹' V ∩ c ⁻¹' (closedBall 0 (Real.exp R))ᶜ)
  have hΩ₀ : IsOpen Ω₀ := hΩ.inter ((hV.preimage (OrbitSurface.continuous_projection K)).inter
    (isClosed_closedBall.isOpen_compl.preimage hRender.continuous))
  have hAΩ₀ : A ⊆ Ω₀ := fun x hx => ⟨hKΩ hx,hKV (hAShape hx),(hBJ (hAShape hx)).2⟩
  obtain ⟨D,hDCompact,hAD,hDΩ⟩ := exists_compact_between ((isCompact_closedBall _ _).image k.continuous) hΩ₀ hAΩ₀
  let Ω' := interior D
  have hΩ' : IsOpen Ω' := isOpen_interior
  have hAΩ' : A ⊆ Ω' := hAD
  have hΩ'Ω : Ω' ⊆ Ω := interior_subset.trans (hDΩ.trans inter_subset_left)
  have hDV : πK '' D ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact (hDΩ hx).2.1
  have hΩ'V : πK '' Ω' ⊆ V := (image_mono interior_subset).trans hDV
  have hDR : Disjoint (c '' D) (closedBall (0 : Plane) (Real.exp R)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hr
    exact (hDΩ hx).2.2 hr
  have hOldV (t : ℝ) : πK (w t) ∈ V := by
    apply hShell
    refine ⟨Or.inl ⟨t,(hwR t).symm⟩,?_⟩
    intro h
    change c (w t) ∈ closedBall (0 : Plane) (Real.exp R) at h
    rw [hwR t,mem_closedBall,dist_zero_right] at h
    exact (hOuter t).not_ge h
  obtain ⟨hNorm,_⟩ := original_fermi_rendered_meridian_segment (γ : SL(2, ℝ)) hγ s
  have hTails := rendered_radial_tails_escape hJ hJ0 m hNorm
  have hSwitch : MeridianSwitchesOriginalJordan m (range fR) :=
    actual_fermi_polar_meridian_switches_original_contour (γ : SL(2, ℝ)) hγ false s q hq hPer hSimpleR hC hTrans
  have hmInj' : Injective m := hmInj
  have hmCont : Continuous m := continuous_subtype_val.comp
    (e.continuous.comp ((OrbitSurface.continuous_projection K).comp hWCont))
  have hCapHits : ∀ x ∈ A, ∀ t, πK x = ray t → t ∈ Icc l r := by
    intro x hx t he
    have hClean := clean_rendered_cap_meets_meridian_only_on_its_chord fR
      (continuous_subtype_val.comp (e.continuous.comp ((OrbitSurface.continuous_projection K).comp
        (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous)))) hPer hSimpleR m hmCont hmInj' hSwitch
      hab hShort hlr hFeet hCut hNoArc hTails
    apply hClean
    change (e (πK (W t))).val ∈ closedRegion J
    rw [←show πK x = πK (W t) from he]
    exact hAShape hx
  let fixedPoints := π ⁻¹' (⋃ i, (fixed i).trace)
  have hFree : Disjoint (π '' fixedPoints) (π '' Ω') := by
    apply disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hΩFix i) hi (image_mono hΩ'Ω hy)
  have hNoInt : Disjoint (π '' interior A) f.trace := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨t,ht⟩
    have hSame : πK x = πK (w t.val) := hIV (hKV (hAShape (interior_subset hx))) (hOldV _)
      ((hP x).trans (ht.symm.trans ((hwProj t).symm.trans (hP _).symm)))
    have hIn := hInt hx
    have hOldC : c x ∈ range fR := ⟨t.val,(hwR t.val).symm.trans (congrArg (fun x => (e x).val) hSame.symm)⟩
    have hPair := original_periodic_meridian_cutPair fR
      (continuous_subtype_val.comp (e.continuous.comp ((OrbitSurface.continuous_projection K).comp
        (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous)))) hPer hSimpleR hab hShort
    exact inside_subset_compl ((hCut.side_subset (fun _ h => jordan_curve_theorem h) hPair hIn).1) hOldC
  have hNoOpenChord : Disjoint (π '' (W '' Ioo l r)) f.trace := by
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨t,ht⟩
    have hWV : πK (W x) ∈ V := hKV (Or.inl (Or.inr ⟨x,Ioo_subset_Icc_self hx,rfl⟩))
    have heq : πK (W x) = πK (w t.val) := hIV hWV (hOldV _)
      ((hP _).trans (ht.symm.trans ((hwProj t).symm.trans (hP _).symm)))
    exact disjoint_left.mp hNoChord ⟨x,hx,rfl⟩ ⟨t.val,
      (hwR t.val).symm.trans (congrArg (fun x => (e x).val) heq.symm)⟩
  let d := originalFermiSecantChart P
  have hNo (t : ℝ) (ht : t ∈ Ioo a b) : (d (w t)).re ≠ s := by
    intro h
    have hwW : w t = W (d (w t)).im := by
      apply d.injective
      rw [originalFermiSecantChart_point]
      exact Complex.ext h rfl
    have he : fR t = m (d (w t)).im := (hwR t).symm.trans (congrArg c hwW)
    exact disjoint_left.mp hNoArc ht ⟨(d (w t)).im,he.symm⟩
  have hD (t : ℝ) (ht : πK (q t) ∈ range ray) : deriv (fun x => (d (w x)).re) t ≠ 0 := by
    obtain ⟨n,hn⟩ := (actual_fermi_cyclic_meridian_mem_iff (γ : SL(2, ℝ)) hγ s (q t)).mp ht
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp δ.property
    have hShift (x : ℝ) : (d (w x)).re = (d (q x)).re + (j : ℝ)*translationLength (γ : SL(2, ℝ)) := by
      have hEq : w x = ((γ : SL(2, ℝ))^j) • q x := by
        change (δ : SL(2, ℝ)) • q x = _
        rw [← hj]
      rw [hEq]
      have he := congrArg Complex.re (original_fermi_secant_chart_deck_zpow (γ : SL(2, ℝ)) hγ (q x) j)
      simpa only [Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero] using he
    have hFn : (fun x => (d (w x)).re) = fun x => (d (q x)).re+(j : ℝ)*translationLength (γ : SL(2, ℝ)) := funext hShift
    have hSmooth : ContDiff ℝ ∞ (fun x => (d (q x)).re) := Complex.reCLM.contDiff.comp
      (originalFermiSecantChart_contDiff_curve P q hq)
    rw [hFn,((hSmooth.differentiable (by simp) t).hasDerivAt.add_const _).deriv]
    exact hTrans t n hn
  have hDa : deriv (fun x => (d (w x)).re) a ≠ 0 := hD a ⟨u, (congrArg πK hWA).symm.trans (hwK a)⟩
  have hDb : deriv (fun x => (d (w x)).re) b ≠ 0 := by
    have hWB : w b = W v := by simpa only [L,R',original_interval_arc_one] using hSame
    exact hD b ⟨v,(congrArg πK hWB).symm.trans (hwK b)⟩
  have hSameEvents : (πK ∘ w) ⁻¹' range ray = (πK ∘ q) ⁻¹' range ray := by
    ext x; simp only [mem_preimage,Function.comp_apply,hwK]
  have hwFin : (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).Finite := by rwa [hSameEvents]
  obtain ⟨M,p',hMove,_,_,_,_,hFix,hOutside,hpV,hpFin,hDrop,hGerms⟩ :=
    exists_actual_periodic_meridian_deletion_retaining_cyclic_contact_germs_of_clean_cap Γ f hf w hw hwReg hwProj hwSimple g hwDeck
      P s hlr hab hShort k Ω' hΩ' (hInj.mono hΩ'Ω) ((image_mono hΩ'Ω).trans hΩInside)
      fixedPoints hFree γ V ray hV hIV hΩ'V hOldV (actual_fermi_cyclic_meridian_isClosedEmbedding _ hγ s)
      (fun _ => rfl) hCapHits hwFin hAΩ' hwFeet hFront' hNoInt hNoOpenChord hNo hDa hDb
  let p₀ (t : ℝ) := M.coverLift (1,q t)
  have hp0 (t : ℝ) : p' t = δΓ • p₀ t := (hMove t).trans (M.coverLift_smul 1 δΓ (q t))
  have hCountEq : (πK ∘ p') ⁻¹' range ray = (πK ∘ p₀) ⁻¹' range ray := by
    ext t
    change πK (p' t) ∈ range ray ↔ πK (p₀ t) ∈ range ray
    rw [hp0]
    exact Iff.of_eq (congrArg (fun x => x ∈ range ray) (OrbitSurface.projection_smul K δ (p₀ t)))
  have hp0V (t : ℝ) : πK (p₀ t) ∈ V := by
    have hDelta : πK (p' t) = πK (p₀ t) := (congrArg πK (hp0 t)).trans
      (OrbitSurface.projection_smul K δ (p₀ t))
    exact hDelta ▸ hpV t
  have hp0Deck (t : ℝ) : p₀ (t+1) = γ • p₀ t := by
    change M.coverLift (1,q (t+1)) = _
    rw [hDeck,M.coverLift_smul]
  obtain ⟨hp0C,hp0Reg,hp0Simple⟩ := M.regular_endpoint_coverLift q hq hReg
  rw [hSameEvents,hCountEq] at hDrop
  rw [hCountEq] at hpFin
  have hFixed (i : ι) (t : unitInterval) (x : ℍ) (hx : π x ∈ (fixed i).trace) : M.coverLift (t,x) = x :=
    hFix t x (mem_iUnion.mpr ⟨i,hx⟩)
  have hMovedShell := actual_cut_motion_transports_protected_original_rendered_shell γ M D hDCompact
    (fun t x hx => hOutside t x (fun he => hx (image_mono interior_subset he))) q (Real.exp R) (Real.exp_pos R)
    (fun i => (fixed i).trace) (fun i x hx => hFixed i 1 x hx) e V hV hIV hDV hDR hC hOrigin hOuter hShell hProtect
  refine ⟨M,p₀,fun _ => rfl,hp0Deck,hp0C,hp0Reg,hp0Simple _ hSimple,
    hFixed,hp0V,hpFin,hDrop,?_,hMovedShell⟩
  let θ (t : ℝ) := (d (p₀ t)).re
  have hθStep (t : ℝ) : θ (t+1) = θ t+translationLength (γ : SL(2, ℝ)) := by
    have he := congrArg Complex.re (original_fermi_secant_chart_periodic_lift_step
      (γ : SL(2, ℝ)) hγ p₀ hp0Deck t)
    simpa only [Complex.add_re,Complex.ofReal_re] using he
  have hDPeriod := periodic_deriv_of_constant_drift hθStep
  have hKPeriod : Periodic (πK ∘ p₀) 1 := by
    intro t
    change πK (p₀ (t+1)) = πK (p₀ t)
    rw [hp0Deck]
    exact OrbitSurface.projection_smul K γK (p₀ t)
  have hPairPeriod : Periodic (fun t => (πK (p₀ t),deriv θ t)) 1 := fun t => Prod.ext (hKPeriod t) (hDPeriod t)
  intro t n ht
  obtain ⟨τ,hτ,hPair⟩ := hPairPeriod.exists_mem_Ico₀ zero_lt_one t
  have htK : πK (p₀ t) ∈ range ray := (actual_fermi_cyclic_meridian_mem_iff (γ : SL(2, ℝ)) hγ s (p₀ t)).mpr ⟨n,ht⟩
  have hEqK : πK (p₀ t) = πK (p₀ τ) := congrArg Prod.fst hPair
  have hτ0 : πK (p₀ τ) ∈ range ray := hEqK ▸ htK
  have hτ' : τ ∈ Ico (0 : ℝ) 1 ∩ (πK ∘ p') ⁻¹' range ray := by
    rw [hCountEq]
    exact ⟨hτ,hτ0⟩
  obtain ⟨hPre,hGerm⟩ := hGerms τ hτ'
  have hqK : πK (q τ) ∈ range ray := hwK τ ▸ hPre
  obtain ⟨m,hm⟩ := (actual_fermi_cyclic_meridian_mem_iff (γ : SL(2, ℝ)) hγ s (q τ)).mp hqK
  have hGerm₀ : p₀ =ᶠ[𝓝 τ] q := hGerm.mono fun x hx =>
    (MulAction.injective δΓ) ((hp0 x).symm.trans hx)
  have hθGerm : θ =ᶠ[𝓝 τ] fun x => (d (q x)).re :=
    hGerm₀.mono fun x hx => congrArg (fun y => (d y).re) hx
  change deriv θ t ≠ 0
  have hEqD : deriv θ t = deriv θ τ := congrArg Prod.snd hPair
  rw [hEqD,hθGerm.deriv_eq]
  exact hTrans τ m hm



include hz in
/-- Original Fermi deletion in the outer shell preserves transversality
of every contact surviving on the original lifted curve. -/
theorem exists_actual_fermi_cyclic_deletion_retaining_transversality_in_original_shell {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (s R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let fR (t : ℝ) := (e (πK (q t))).val
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let B := closedRegion (range fR) \ closedBall 0 (Real.exp R)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      ((fun x : OrbitSurface K => (e x).val) ⁻¹' B) ⊆ V →
      (∀ i, Disjoint (fixed i).trace (p '' ((fun x : OrbitSurface K => (e x).val) ⁻¹' B))) →
      IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
      (∀ (t : ℝ) (n : ℤ), (originalFermiSecantChart P (q t)).re = s+(n : ℝ)*translationLength (γ : SL(2, ℝ)) →
        deriv (fun x => (originalFermiSecantChart P (q x)).re) t ≠ 0) → S.Finite → 1 < S.ncard →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun y => (w y : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
        (∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x) ∧
        (∀ t, πK (w t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).ncard + 2 = S.ncard ∧
        ∀ (t : ℝ) (n : ℤ), (originalFermiSecantChart P (w t)).re = s+(n : ℝ)*translationLength (γ : SL(2, ℝ)) →
          deriv (fun x => (originalFermiSecantChart P (w x)).re) t ≠ 0 := by
  intro P K πK p e fR ray B S V hV hIV hVIn hShell hProtect hC hOrigin hOuter hTrans hFin hTwo
  obtain ⟨M,w,hMove,hDeckW,hSmooth,hRegular,hSimpleW,hFix,hW,hFinite,hDrop,hTransW,_⟩ :=
    exists_actual_fermi_cyclic_deletion_retaining_original_outer_shell Δ F z hz
      γ hγ s R f hf q hq hReg hProj hSimple hDeck fixed hNonNull
      V hV hIV hVIn hShell hProtect hC hOrigin hOuter hTrans hFin hTwo
  exact ⟨M,w,hMove,hDeckW,hSmooth,hRegular,hSimpleW,hFix,hW,hFinite,hDrop,hTransW⟩

include hz in
/-- A physical motion in the original outer Fermi shell removes exactly
two contacts of the written period while fixing every protected contour. -/
theorem exists_actual_fermi_cyclic_deletion_in_original_rendered_shell {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (s R : ℝ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun y => (q y : ℂ)) t ≠ 0)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let P := conjugator γ hγ
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let πK := OrbitSurface.projection K
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let e := original_fermi_jordan_rendering γ hγ
    let fR (t : ℝ) := (e (πK (q t))).val
    let ray (r : ℝ) := πK (P • fermiPoint r s)
    let B := closedRegion (range fR) \ closedBall 0 (Real.exp R)
    let S := Ico (0 : ℝ) 1 ∩ (πK ∘ q) ⁻¹' range ray
    ∀ V : Set (OrbitSurface K), IsOpen V → InjOn p V → p '' V ⊆ interior (imageDomain Γ C) →
      ((fun x : OrbitSurface K => (e x).val) ⁻¹' B) ⊆ V →
      (∀ i, Disjoint (fixed i).trace (p '' ((fun x : OrbitSurface K => (e x).val) ⁻¹' B))) →
      IsJordanCurve (range fR) → (0 : Plane) ∈ inside (range fR) → (∀ t, Real.exp R < ‖fR t‖) →
      (∀ (t : ℝ) (n : ℤ), (originalFermiSecantChart P (q t)).re = s+(n : ℝ)*translationLength (γ : SL(2, ℝ)) →
        deriv (fun x => (originalFermiSecantChart P (q x)).re) t ≠ 0) → S.Finite → 1 < S.ncard →
      ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
        (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
        ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun y => (w y : ℂ)) t ≠ 0) ∧
        InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
        (∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x) ∧
        (∀ t, πK (w t) ∈ V) ∧ (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (πK ∘ w) ⁻¹' range ray).ncard + 2 = S.ncard := by
  intro P K πK p e fR ray B S V hV hIV hVIn hShell hProtect hC hOrigin hOuter hTrans hFin hTwo
  obtain ⟨M,w,hMove,hDeckW,hSmooth,hRegular,hSimpleW,hFix,hW,hFinite,hDrop,_⟩ :=
    exists_actual_fermi_cyclic_deletion_retaining_transversality_in_original_shell Δ F z hz
      γ hγ s R f hf q hq hReg hProj hSimple hDeck fixed hNonNull
      V hV hIV hVIn hShell hProtect hC hOrigin hOuter hTrans hFin hTwo
  exact ⟨M,w,hMove,hDeckW,hSmooth,hRegular,hSimpleW,hFix,hW,hFinite,hDrop⟩

end WP.Spectral.RelativeGeodesic
