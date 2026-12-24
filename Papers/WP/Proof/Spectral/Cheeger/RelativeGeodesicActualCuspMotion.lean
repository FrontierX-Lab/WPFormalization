import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Papers.WP.Proof.Geometry.ActualJointCuspCylinders
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningTraceData
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea

/-! A jointly smooth real-line translation on each prescribed track, with
compact support in an open interval. Small increasing steps are iterated,
so the support margin need not control the size of the total displacement. -/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- A bounded smooth displacement extends to an ambient motion of the line.
The exact translation applies whenever the initial and translated positions
belong to the chosen closed subinterval. -/
theorem exists_supported_line_translation {L a b U D : ℝ}
    (hL : L < a) (hab : a ≤ b) (hU : b < U)
    (d : ℝ → ℝ) (hd : ContDiff ℝ (⊤ : ℕ∞) d)
    (hd0 : d 0 = 0) (hD : 0 ≤ D) (hBound : ∀ t, |d t| ≤ D) :
    ∃ F : ℝ → ℝ ≃ₜ ℝ,
      F 0 = Homeomorph.refl ℝ ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℝ → ℝ)) ∧
      (∀ t x, x ∉ Ioo L U → F t x = x) ∧
      ∀ t x, x ∈ Icc a b → x + d t ∈ Icc a b → F t x = x + d t := by
  let ψ : ℝ → ℝ := fun x =>
    Real.smoothTransition ((x - L) / (a - L)) *
      Real.smoothTransition ((U - x) / (U - b))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp [ψ]
    fun_prop
  have ψZero {x : ℝ} (hx : x ∉ Ioo L U) : ψ x = 0 := by
    have h : x ≤ L ∨ U ≤ x := by
      simpa only [mem_Ioo, not_and_or, not_lt] using hx
    rcases h with hl | hu
    · simp [ψ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr hL.le))]
    · simp [ψ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hU.le))]
  have ψOne {x : ℝ} (hx : x ∈ Icc a b) : ψ x = 1 := by
    have hl : 1 ≤ (x - L) / (a - L) := (le_div_iff₀ (sub_pos.mpr hL)).mpr (by linarith [hx.1])
    have hu : 1 ≤ (U - x) / (U - b) := (le_div_iff₀ (sub_pos.mpr hU)).mpr (by linarith [hx.2])
    simp [ψ, Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hu]
  have hDeriv : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨C₀, hC₀⟩ := ((isCompact_Icc (a := L) (b := U)).image hDeriv.abs).bddAbove
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hψDeriv (x : ℝ) : |deriv ψ x| ≤ C := by
    by_cases hx : x ∈ Icc L U
    · exact (hC₀ (mem_image_of_mem (fun y => |deriv ψ y|) hx)).trans (le_max_left _ _)
    · have hEq : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_Icc.isOpen_compl.mem_nhds hx)] with y hy
        exact ψZero (fun h => hy (Ioo_subset_Icc_self h))
      rw [hEq.deriv_eq, deriv_const, abs_zero]
      exact hC
  obtain ⟨m, hm⟩ := exists_nat_gt (D * C + 1)
  have hmR : 0 < (m : ℝ) := lt_trans (by linarith [mul_nonneg hD hC]) hm
  have hmNe : (m : ℝ) ≠ 0 := hmR.ne'
  let g : ℝ → ℝ → ℝ := fun t x => x + (d t / (m : ℝ)) * ψ x
  have gSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) := by
    dsimp [g]
    fun_prop
  have gSmoothSlice (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (g t) :=
    gSmooth.comp (contDiff_const.prodMk contDiff_id)
  have gFix (t x : ℝ) (hx : x ∉ Ioo L U) : g t x = x := by simp [g, ψZero hx]
  have gDerivPositive (t x : ℝ) : 0 < deriv (g t) x := by
    have hψD := (hψ.differentiable (by simp) x).hasDerivAt
    have hdg := (hasDerivAt_id x).add (hψD.const_mul (d t / (m : ℝ)))
    have he : deriv (g t) x = 1 + (d t / (m : ℝ)) * deriv ψ x := hdg.deriv
    have hAbs : |(d t / (m : ℝ)) * deriv ψ x| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hmR]
      calc
        (|d t| / (m : ℝ)) * |deriv ψ x| ≤ (D / (m : ℝ)) * C :=
          mul_le_mul (div_le_div_of_nonneg_right (hBound t) hmR.le)
            (hψDeriv x) (abs_nonneg _) (div_nonneg hD hmR.le)
        _ = D * C / (m : ℝ) := div_mul_eq_mul_div _ _ _
        _ < 1 := (div_lt_one hmR).mpr (by linarith)
    rw [he]
    linarith only [(abs_lt.mp hAbs).1]
  have gSurj (t : ℝ) : Function.Surjective (g t) := by
    intro y
    let R := |y| + |L| + |U| + 1
    have hY : y ∈ Icc (-R) R := abs_le.mp (by
      dsimp [R]
      linarith [abs_nonneg L, abs_nonneg U])
    have hleft : g t (-R) = -R := gFix t _ (fun h => by
      have hL' := h.1
      dsimp [R] at hL'
      linarith [neg_abs_le L, abs_nonneg y, abs_nonneg U])
    have hright : g t R = R := gFix t _ (fun h => by
      have hU' := h.2
      dsimp [R] at hU'
      linarith [le_abs_self U, abs_nonneg y, abs_nonneg L])
    apply intermediate_value_univ (-R) R (gSmoothSlice t).continuous
    simpa only [hleft, hright] using hY
  let e (t : ℝ) : ℝ ≃ₜ ℝ :=
    ((strictMono_of_deriv_pos (gDerivPositive t)).orderIsoOfSurjective _ (gSurj t)).toHomeomorph
  have eInv (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) ((e t).symm : ℝ → ℝ) :=
    (e t).contDiff_symm_deriv (fun x => (gDerivPositive t x).ne')
      (fun x => ((gSmoothSlice t).differentiable (by simp) x).hasDerivAt) (gSmoothSlice t)
  let F : ℕ → ℝ → ℝ ≃ₜ ℝ :=
    Nat.rec (fun _ => Homeomorph.refl ℝ) (fun _ step t => (step t).trans (e t))
  have hFSmooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F k p.1 p.2) := by
    induction k with
    | zero => exact contDiff_snd
    | succ k ih => exact gSmooth.comp (contDiff_fst.prodMk ih)
  have hFInv (k : ℕ) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) ((F k t).symm : ℝ → ℝ) := by
    induction k with
    | zero => exact contDiff_id
    | succ k ih => exact ih.comp (eInv t)
  have hFZero (k : ℕ) (x : ℝ) : F k 0 x = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change g 0 (F k 0 x) = x
      simp [g, hd0, ih]
  have hFFix (k : ℕ) (t x : ℝ) (hx : x ∉ Ioo L U) : F k t x = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change g t (F k t x) = x
      rw [ih, gFix t x hx]
  refine ⟨F m, Homeomorph.ext (hFZero m), hFSmooth m, hFInv m, hFFix m, ?_⟩
  intro t x hx hxt
  have hPoints (k : ℕ) (hk : k ≤ m) :
      x + (k : ℝ) * (d t / (m : ℝ)) ∈ Icc a b := by
    let u := (k : ℝ) / (m : ℝ)
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hmR.le
    have hu1 : u ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hk)
    have hmConv := convex_Icc a b hx hxt (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
    convert hmConv using 1 <;> dsimp [u] <;> ring
  have hIterate (k : ℕ) (hk : k ≤ m) :
      F k t x = x + (k : ℝ) * (d t / (m : ℝ)) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      have hk' : k ≤ m := (Nat.le_succ k).trans hk
      change g t (F k t x) = _
      rw [ih hk']
      dsimp [g]
      rw [ψOne (hPoints k hk'), Nat.cast_succ]
      ring
  rw [hIterate m le_rfl, ← mul_div_assoc, mul_div_cancel_left₀ _ hmNe]

end WP.Spectral.RelativeGeodesic

/-! Transfer a supported smooth height motion to the original embedded cusp. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Conjugate a supported line isotopy in the actual cusp, keeping the signed
angular coordinate. Smoothness is checked in the real ambient covering
coordinates at each point. -/
theorem exists_ambient_cusp_height_motion
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heQuarter : e ≤ 1 / 4)
    (hInside : cuspClassRegionAt Γ e c ⊆ interior (imageDomain Γ C))
    {L U : ℝ} (hL : cuspCutHeight (cuspClassShift Γ c) e < L)
    (F : ℝ → ℝ ≃ₜ ℝ) (hFzero : F 0 = Homeomorph.refl ℝ)
    (hFSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2))
    (hFInv : ∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℝ → ℝ))
    (hFout : ∀ t x, x ∉ Ioo L U → F t x = x) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      ∀ (t h s : ℝ), cuspCutHeight (cuspClassShift Γ c) e < h →
        A.map t (actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0 (-h, s)) =
          actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0 (-(F t h), s) := by
  classical
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let cut := cuspCutHeight q e
  let hForm := cuspClassFrame_form Γ c
  have hq : q ≠ 0 := cuspClassShift_ne_zero Γ c
  let Z := AddCircle q × Ioi cut
  let j : C(Z, OrbitSurface Γ) := actualOpenCuspCylinder Γ γ.val P q hForm e
  have hJ : IsOpenEmbedding j :=
    actualOpenCuspCylinder_isOpenEmbedding Γ γ.val γ.property P q hForm hq e he heQuarter
  have hRange : range j = cuspClassRegionAt Γ e c := by
    rw [cuspClassRegionAt_representative]
    exact range_actualOpenCuspCylinder Γ γ.val P q hForm hq e he
  let E := hJ.isEmbedding.toHomeomorph
  let K := actualCuspBand Γ γ.val P q hForm L U
  have hK : IsCompact K := isCompact_actualCuspBand Γ γ.val P q hForm hq L U
  have hKRange : K ⊆ range j := by
    rintro x ⟨⟨θ, h⟩, hh, rfl⟩
    exact ⟨(θ, ⟨h, hL.trans_le hh.2.1⟩), rfl⟩
  have hKSub : K ⊆ interior (imageDomain Γ C) := hKRange.trans (hRange.symm ▸ hInside)
  have hMap (h s : ℝ) (hh : cut < h) :
      actualAmbientCuspMap Γ P 0 (-h, s) = j ((s : AddCircle q), ⟨h, hh⟩) := by
    rw [actualAmbientCuspMap_eq_cylinder Γ γ.val P q hForm]
    change actualCylinderInclusion Γ γ.val P q hForm ((s : AddCircle q), 0 - -h) =
      actualCylinderInclusion Γ γ.val P q hForm ((s : AddCircle q), h)
    rw [zero_sub, neg_neg]
  have hFixedLow (t h : ℝ) (hh : h ≤ cut) : F t h = h :=
    hFout t h (fun ht => (not_lt_of_ge (hh.trans hL.le)) ht.1)
  have hFmem (t h : ℝ) : cut < F t h ↔ cut < h := by
    constructor
    · intro hh
      by_contra! hn
      rw [hFixedLow t h hn] at hh
      exact (not_lt_of_ge hn) hh
    · intro hh
      by_contra! hn
      have heq : F t h = h := (F t).injective (hFixedLow t (F t h) hn)
      exact (not_lt_of_ge hn) (heq.symm ▸ hh)
  have hGmem (t h : ℝ) (hh : cut < h) : cut < (F t).symm h := by
    apply (hFmem t ((F t).symm h)).mp
    simpa only [Homeomorph.apply_symm_apply] using hh
  let fZ (t : ℝ) (z : Z) : Z := (z.1, ⟨F t z.2.val, (hFmem t _).mpr z.2.property⟩)
  let gZ (t : ℝ) (z : Z) : Z := (z.1, ⟨(F t).symm z.2.val, hGmem t _ z.2.property⟩)
  have hGf (t : ℝ) (z : Z) : gZ t (fZ t z) = z :=
    Prod.ext rfl (Subtype.ext ((F t).symm_apply_apply _))
  have hFg (t : ℝ) (z : Z) : fZ t (gZ t z) = z :=
    Prod.ext rfl (Subtype.ext ((F t).apply_symm_apply _))
  let f (t : ℝ) (x : OrbitSurface Γ) :=
    if hx : x ∈ range j then j (fZ t (E.symm ⟨x, hx⟩)) else x
  let g (t : ℝ) (x : OrbitSurface Γ) :=
    if hx : x ∈ range j then j (gZ t (E.symm ⟨x, hx⟩)) else x
  have hFj (t : ℝ) (z : Z) : f t (j z) = j (fZ t z) := by
    have hz : j z ∈ range j := ⟨z, rfl⟩
    dsimp only [f]
    rw [dif_pos hz]
    exact congrArg (fun v : Z => j (fZ t v)) (E.symm_apply_apply z)
  have hGj (t : ℝ) (z : Z) : g t (j z) = j (gZ t z) := by
    have hz : j z ∈ range j := ⟨z, rfl⟩
    dsimp only [g]
    rw [dif_pos hz]
    exact congrArg (fun v : Z => j (gZ t v)) (E.symm_apply_apply z)
  have hLeft (t : ℝ) : Function.LeftInverse (g t) (f t) := by
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      rw [hFj, hGj, hGf]
    · simp only [f, g, dif_neg hx]
  have hRight (t : ℝ) : Function.RightInverse (g t) (f t) := by
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      rw [hGj, hFj, hFg]
    · simp only [f, g, dif_neg hx]
  have hFix (t : ℝ) (x : OrbitSurface Γ) (hx : x ∉ K) : f t x = x := by
    by_cases hxr : x ∈ range j
    · obtain ⟨z, rfl⟩ := hxr
      have hz : z.2.val ∉ Ioo L U := fun hh =>
        hx ⟨(z.1, z.2.val), ⟨mem_univ _, Ioo_subset_Icc_self hh⟩, rfl⟩
      rw [hFj t z, show fZ t z = z from Prod.ext rfl (Subtype.ext (hFout t _ hz))]
    · exact dif_neg hxr
  have hFixInv (t : ℝ) (x : OrbitSurface Γ) (hx : x ∉ K) : g t x = x :=
    (congrArg (g t) (hFix t x hx)).symm.trans (hLeft t x)
  have hCoordinates (x : OrbitSurface Γ) (hx : x ∈ range j) :
      ∃ u : OrbitSurface Γ → ℝ × ℝ,
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) u x ∧
        ∀ᶠ y in 𝓝 x, ∃ hy : cut < -(u y).1,
          y = j (((u y).2 : AddCircle q), ⟨-(u y).1, hy⟩) := by
    obtain ⟨z, hz⟩ := hx
    obtain ⟨s, hs⟩ := (show Function.Surjective ((↑) : ℝ → AddCircle q) from
      QuotientAddGroup.mk_surjective) z.1
    let a := P • ambientCuspUpper 0 (-z.2.val, s)
    have ha : OrbitSurface.projection Γ a = x := by
      change actualAmbientCuspMap Γ P 0 (-z.2.val, s) = x
      rw [hMap z.2.val s z.2.property, hs]
      exact hz
    let loc := OrbitSurface.localInverse Γ a
    have hAt : a ∈ loc.target :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
    have hxLoc : x ∈ loc.source := by
      simpa only [loc, OrbitSurface.localInverse_symm, ha] using loc.map_target hAt
    have hLocx : loc x = a := by
      simpa only [loc, OrbitSurface.localInverse_symm, ha] using loc.right_inv hAt
    let u := actualAmbientCuspLocalForward Γ a P 0
    have hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) u x :=
      (((actualAmbientCuspLocalForward_realAnalytic Γ a P 0) x hxLoc).contMDiffAt
        (loc.open_source.mem_nhds hxLoc)).of_le le_top
    have hux : u x = (-z.2.val, s) := by
      change ambientCuspForward P 0 (loc x) = _
      rw [hLocx]
      exact ambientCuspForward_frame_upper P 0 _
    have hHeight : cut < -(u x).1 := by
      rw [hux]
      simpa only [neg_neg] using (Set.mem_Ioi.mp z.2.property)
    have hHeightCont : ContinuousAt (fun y => -(u y).1) x := hu.continuousAt.fst.neg
    refine ⟨u, hu, ?_⟩
    filter_upwards [loc.open_source.mem_nhds hxLoc,
      hHeightCont (isOpen_Ioi.mem_nhds hHeight)] with y hyLoc hy
    have hpy : OrbitSurface.projection Γ (loc y) = y := by
      simpa only [loc, OrbitSurface.localInverse_symm] using loc.left_inv hyLoc
    have hRecover : actualAmbientCuspMap Γ P 0 (u y) = y := by
      change OrbitSurface.projection Γ
        (P • ambientCuspUpper 0 (ambientCuspForward P 0 (loc y))) = y
      rw [ambientCuspFrame_forward, hpy]
    refine ⟨hy, hRecover.symm.trans ?_⟩
    simpa only [neg_neg, Prod.eta] using hMap (-(u y).1) (u y).2 hy
  have hMotionCoord : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (ℝ × ℝ) => (-(F p.1 (-p.2.1)), p.2.2)) :=
    (hFSmooth.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).neg))).neg.prodMk
      (contDiff_snd.comp contDiff_snd)
  have hSmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun p : ℝ × OrbitSurface Γ => f p.1 p.2) := by
    intro p
    by_cases hp : p.2 ∈ range j
    · obtain ⟨u, hu, hEvent⟩ := hCoordinates p.2 hp
      have hLocalIn : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × (ℝ × ℝ))
          (⊤ : ℕ∞) (fun v : ℝ × OrbitSurface Γ => (v.1, u v.2)) p :=
        contMDiffAt_fst.prodMk_space (hu.comp p contMDiffAt_snd)
      have hLocal := ((actualAmbientCuspMap_realAnalytic Γ P 0
        (-(F p.1 (-(u p.2).1)), (u p.2).2)).of_le (show (⊤ : ℕ∞) ≤ ω from le_top)).comp p
        (hMotionCoord.contMDiff.contMDiffAt.comp p hLocalIn)
      apply hLocal.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt hEvent] with v hv
      obtain ⟨hh, hCoord⟩ := hv
      change f v.1 v.2 =
        actualAmbientCuspMap Γ P 0 (-(F v.1 (-(u v.2).1)), (u v.2).2)
      have hC := congrArg (f v.1) hCoord
      rw [hFj] at hC
      exact hC.trans (hMap _ _ ((hFmem v.1 _).mpr hh)).symm
    · have hp' : p.2 ∉ K := fun h => hp (hKRange h)
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hp')]
        with v hv
      exact hFix v.1 v.2 hv
  have hSmoothInv (t : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (g t) := by
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨u, hu, hEvent⟩ := hCoordinates x hx
      have hInvCoord : ContDiff ℝ (⊤ : ℕ∞)
          (fun v : ℝ × ℝ => (-((F t).symm (-v.1)), v.2)) :=
        (((hFInv t).comp contDiff_fst.neg).neg).prodMk contDiff_snd
      have hLocal := ((actualAmbientCuspMap_realAnalytic Γ P 0
        (-((F t).symm (-(u x).1)), (u x).2)).of_le (show (⊤ : ℕ∞) ≤ ω from le_top)).comp x
        (hInvCoord.contMDiff.contMDiffAt.comp x hu)
      apply hLocal.congr_of_eventuallyEq
      filter_upwards [hEvent] with y hy
      obtain ⟨hh, hCoord⟩ := hy
      change g t y = actualAmbientCuspMap Γ P 0 (-((F t).symm (-(u y).1)), (u y).2)
      have hC := congrArg (g t) hCoord
      rw [hGj] at hC
      exact hC.trans (hMap _ _ (hGmem t _ hh)).symm
    · have hx' : x ∉ K := fun h => hx (hKRange h)
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      exact hFixInv t y hy
  let Amap (t : ℝ) : OrbitSurface Γ ≃ₜ OrbitSurface Γ :=
    { toFun := f t
      invFun := g t
      left_inv := hLeft t
      right_inv := hRight t
      continuous_toFun := hSmooth.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hSmoothInv t).continuous }
  have hStart : Amap 0 = Homeomorph.refl _ := by
    ext x
    change f 0 x = x
    by_cases hx : x ∈ range j
    · obtain ⟨z, rfl⟩ := hx
      have hzeroZ : fZ 0 z = z := Prod.ext rfl (Subtype.ext (by
        change F 0 z.2.val = z.2.val
        simp only [hFzero, Homeomorph.refl_apply, id_eq]))
      rw [hFj, hzeroZ]
    · exact dif_neg hx
  let A : CompactCutIsotopy Γ C := ⟨Amap, hStart, hSmooth, hSmoothInv,
    ⟨K, hK, hKSub, hFix⟩⟩
  refine ⟨A, ?_, ?_⟩
  · intro t x hx
    exact hFix t x (fun h => hx (hRange ▸ hKRange h))
  · intro t h s hh
    change f t (actualAmbientCuspMap Γ P 0 (-h, s)) = actualAmbientCuspMap Γ P 0 (-(F t h), s)
    rw [hMap h s hh, hMap (F t h) s ((hFmem t h).mpr hh), hFj] <;> rfl

/-- The original horocycle action, with a common compact support chosen from
the finite family of initial and final heights. -/
theorem exists_ambient_horocycle_push_proved
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heQuarter : e < 1 / 4)
    (hInside : cuspClassRegionAt Γ e c ⊆ interior (imageDomain Γ C))
    {n : ℕ} (height phase orient : Fin n → ℝ) (hDistinct : Function.Injective height)
    (hHigh : ∀ i, cuspCutHeight (cuspClassShift Γ c) e < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.map t.val (actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-height i, cuspClassShift Γ c * (phase i + orient i * s))) =
        actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-(height i + d * Real.smoothTransition t.val),
            cuspClassShift Γ c * (phase i + orient i * s)) := by
  clear hDistinct hOrient
  let cut := cuspCutHeight (cuspClassShift Γ c) e
  let heights : Set ℝ := insert (cut + 1) (range height)
  have hHeights : IsCompact heights := ((finite_range height).insert _).isCompact
  have hNe : heights.Nonempty := ⟨cut + 1, mem_insert _ _⟩
  obtain ⟨a, ha, hMin⟩ := hHeights.exists_isMinOn hNe continuous_id.continuousOn
  obtain ⟨b, hb, hMax⟩ := hHeights.exists_isMaxOn hNe continuous_id.continuousOn
  have hca : cut < a := by
    rcases (mem_insert_iff.mp ha) with h | ⟨i, hi⟩
    · rw [h]
      linarith
    · rw [← hi]
      exact hHigh i
  let L := (cut + a) / 2
  let U := b + d + 1
  have hcL : cut < L := by dsimp [L]; linarith
  have hLa : L < a := by dsimp [L]; linarith
  have hab : a ≤ b + d := (isMinOn_iff.mp hMin _ hb).trans (le_add_of_nonneg_right hd)
  have hbU : b + d < U := by dsimp [U]; linarith
  let δ : ℝ → ℝ := fun t => d * Real.smoothTransition t
  have hδ : ContDiff ℝ (⊤ : ℕ∞) δ :=
    contDiff_const.mul Real.smoothTransition.contDiff
  have hδzero : δ 0 = 0 := by simp [δ, Real.smoothTransition.zero]
  have hδNonneg (t : ℝ) : 0 ≤ δ t := mul_nonneg hd (Real.smoothTransition.nonneg t)
  have hδLe (t : ℝ) : δ t ≤ d := by
    simpa only [δ, mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hd
  obtain ⟨F, hF0, hFS, hFI, hFout, hLine⟩ :=
    exists_supported_line_translation hLa hab hbU δ hδ hδzero hd
      (fun t => (abs_of_nonneg (hδNonneg t)).symm ▸ hδLe t)
  obtain ⟨A, hFix, hAction⟩ :=
    exists_ambient_cusp_height_motion Γ c e he heQuarter.le hInside hcL F hF0 hFS hFI hFout
  refine ⟨A, hFix, ?_⟩
  intro i t s
  have hi : height i ∈ heights := mem_insert_of_mem _ (mem_range_self i)
  have hMinI : a ≤ height i := isMinOn_iff.mp hMin _ hi
  have hMaxI : height i ≤ b := isMaxOn_iff.mp hMax _ hi
  have hBase : height i ∈ Icc a (b + d) :=
    ⟨hMinI, hMaxI.trans (le_add_of_nonneg_right hd)⟩
  have hEnd : height i + δ t.val ∈ Icc a (b + d) :=
    ⟨hMinI.trans (le_add_of_nonneg_right (hδNonneg t.val)), add_le_add hMaxI (hδLe t.val)⟩
  have hEq := hAction t.val (height i) (cuspClassShift Γ c * (phase i + orient i * s)) (hHigh i)
  rw [hLine t.val (height i) hBase hEnd] at hEq
  exact hEq


end WP.Spectral.RelativeGeodesic

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane Topology
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps



namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "depth" => finiteCutCuspDepth Δ F z hz / 2

/-- On the original cut piece, push already positioned peripheral horocycles
with compact support in their own cusp. The common shift preserves their order. -/
theorem finiteCut_cusp_ambient_horocycle_push_proved
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heDepth : e ≤ depth)
    {n : ℕ} (height phase orient : Fin n → ℝ) (hDistinct : Function.Injective height)
    (hHigh : ∀ i, cuspCutHeight (cuspClassShift Γ c) e < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.map t.val (actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-height i, cuspClassShift Γ c * (phase i + orient i * s))) =
        actualAmbientCuspMap Γ (cuspClassFrame Γ c) 0
          (-(height i + d * Real.smoothTransition t.val),
            cuspClassShift Γ c * (phase i + orient i * s)) := by
  have hDepth := finiteCutCuspDepth_lt_quarter Δ F z hz
  have hInside : cuspClassRegionAt Γ e c ⊆ componentOrbitImage Δ F z := by
    apply Subset.trans _ (finiteCut_closed_cusp_inside Δ F z hz c)
    refine Subset.trans ?_ subset_closure
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy.trans_le (mul_le_mul_of_nonneg_left heDepth (by norm_num)), rfl⟩
  rw [componentOrbitImage_eq_domain_interior Δ F z hz] at hInside
  exact exists_ambient_horocycle_push_proved Γ c e he (by linarith) hInside
    height phase orient hDistinct hHigh hOrient d hd

/-- The cusp push moves the original lifted horocycle to the literal higher
one with the same longitudinal parameter at every time. -/
theorem finiteCut_cusp_ambient_horocycle_push_with_lifts_proved
    (c : ParabolicCuspClass Γ) (e : ℝ) (he : 0 < e) (heDepth : e ≤ depth)
    {n : ℕ} (height phase orient : Fin n → ℝ) (hDistinct : Function.Injective height)
    (hHigh : ∀ i, cuspCutHeight (cuspClassShift Γ c) e < height i)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1)
    (d : ℝ) (hd : 0 ≤ d) :
    let lift (a : ℝ) (i : Fin n) (s : ℝ) := cuspClassFrame Γ c •
      ambientCuspUpper 0 (-(height i + a), cuspClassShift Γ c * (phase i + orient i * s))
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ cuspClassRegionAt Γ e c → A.map t x = x) ∧
      (∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        A.coverLift (t, lift 0 i s) = lift (d * Real.smoothTransition t.val) i s) := by
  let lift (a : ℝ) (i : Fin n) (s : ℝ) := cuspClassFrame Γ c •
    ambientCuspUpper 0 (-(height i + a), cuspClassShift Γ c * (phase i + orient i * s))
  obtain ⟨A, hFix, hAction⟩ := finiteCut_cusp_ambient_horocycle_push_proved Δ F z hz c e he heDepth
    height phase orient hDistinct hHigh hOrient d hd
  refine ⟨A, hFix, ?_⟩
  intro i t s
  let L (t : unitInterval) := lift (d * Real.smoothTransition t.val) i s
  have hL : Continuous L := by
    have hClock : Continuous (fun t : unitInterval => Real.smoothTransition t.val) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp continuous_subtype_val
    have hCoordinate : Continuous (fun t : unitInterval =>
        (-(height i + d * Real.smoothTransition t.val),
          cuspClassShift Γ c * (phase i + orient i * s))) :=
      ((continuous_const.add (continuous_const.mul hClock)).neg).prodMk continuous_const
    exact (isometry_smul ℍ (cuspClassFrame Γ c)).continuous.comp
      ((ambientCuspUpper_realAnalytic 0).continuous.comp hCoordinate)
  have h0 : L 0 = lift 0 i s := by
    change lift (d * Real.smoothTransition (0 : ℝ)) i s = lift 0 i s
    rw [Real.smoothTransition.zero, mul_zero]
  have hProjection : OrbitSurface.projection Γ ∘ (fun t : unitInterval => A.coverLift (t, lift 0 i s)) =
      OrbitSurface.projection Γ ∘ L := by
    funext t
    rw [Function.comp_apply, A.coverLift_projected]
    simpa only [L, lift, Function.comp_apply, actualAmbientCuspMap, add_zero] using hAction i t s
  have hEqual := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) hL hProjection 0
    ((A.coverLift_zero _).trans h0.symm)
  exact congrFun hEqual t


end WP.Spectral.RelativeGeodesic
