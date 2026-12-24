import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalAnnulusAffineSeam

/-! A global smooth lift of the original ambient annulus, normalized to
agree with its specified lift over the entire parameter square. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Function Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
  {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {motion : ℕ → CompactCutIsotopy Γ C}

/-- The actual annular lift extends globally in its written time and
curve parameters. After dividing by the original frame its seam is
identified by one affine deck map at all real times. -/
theorem StraighteningAnnulus.exists_smooth_normalized_original_lift
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n)
    (hSmooth : smoothClosedLoop Γ C (f i)) :
    ∃ L : C(ℝ × ℝ,ℍ), ContDiff ℝ ∞ (fun p => (L p : ℂ)) ∧
      (∀ t s : unitInterval, L (t.val,s.val) = (A.frame i)⁻¹ • A.lift k i (t,s)) ∧
      ∃ a b : ℝ, 0 < a ∧ ∀ t : ℝ,
        (L (t,1)).re = a*(L (t,0)).re+b ∧ (L (t,1)).im = a*(L (t,0)).im := by
  let π := OrbitSurface.projection Γ
  let P := A.frame i
  let γ := A.deck i
  let M := motion k
  obtain ⟨q,δ,hq,hQproj,hDeck⟩ := smoothClosedLoop_exists_smooth_deck_lift Γ (f i) hSmooth
  have hQc : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hQ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) q := by
    intro t
    have hUp := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex (q t).im_pos)).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)
    convert hUp.comp t hq.contMDiff.contMDiffAt using 1
    funext s
    exact (UpperHalfPlane.ofComplex_apply (q s)).symm
  have hπ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) π := fun z =>
    (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ z)).of_le le_top
  let p : C(ℝ × ℝ,OrbitSurface Γ) :=
    ⟨fun w => M.map w.1 (π (q w.2)),M.smooth.continuous.comp
      (continuous_fst.prodMk ((OrbitSurface.continuous_projection Γ).comp (hQc.comp continuous_snd)))⟩
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) p :=
    M.smooth.comp (contDiff_fst.contMDiff.prodMk (hπ.comp (hQ.comp contDiff_snd.contMDiff)))
  let z₀ : ℍ := A.lift k i (0,0)
  have hz₀ : π z₀ = p (0,0) := by
    change π (A.lift k i (0,0)) = M.map 0 (π (q 0))
    exact (A.projected k i 0 0).trans (congrArg (M.map 0) (hQproj 0).symm)
  let _ : ContractibleSpace (Set.univ : Set (ℝ × ℝ)) :=
    (convex_univ : Convex ℝ (Set.univ : Set (ℝ × ℝ))).contractibleSpace ⟨(0,0),Set.mem_univ _⟩
  let _ : ContractibleSpace (ℝ × ℝ) := (Homeomorph.Set.univ (ℝ × ℝ)).symm.contractibleSpace
  obtain ⟨U,⟨hU0,hUproj⟩,_⟩ := (OrbitSurface.projection_isCoveringMap Γ).existsUnique_continuousMap_lifts
    p ((0,0) : ℝ × ℝ) z₀ hz₀
  have hU (x : ℝ × ℝ) : π (U x) = p x := congrFun hUproj x
  have hUSmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) U := by
    intro x
    let a := U x
    let loc := OrbitSurface.localInverse Γ a
    have hA : a ∈ loc.target :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
    have hI : π a ∈ loc.source := by
      simpa only [loc,OrbitSurface.localInverse_symm] using loc.map_target hA
    have hLoc := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hI)).of_le
      (show (⊤ : ℕ∞) ≤ ω from le_top)
    have hPi : π a = p x := hU x
    rw [hPi] at hLoc
    apply (hLoc.comp x (hp x)).congr_of_eventuallyEq
    filter_upwards [U.continuous.continuousAt (loc.open_target.mem_nhds hA)] with y hy
    change U y = loc (p y)
    rw [← hU]
    simpa only [loc,OrbitSurface.localInverse_symm] using (loc.right_inv hy).symm
  let e (w : unitInterval × unitInterval) := ((w.1.val,w.2.val) : ℝ × ℝ)
  have he : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hSquareProj : π ∘ (U ∘ e) = π ∘ (A.lift k i) := by
    funext w
    rcases w with ⟨t,s⟩
    change π (U (t.val,s.val)) = π (A.lift k i (t,s))
    exact (hU _).trans ((congrArg (M.map t.val) (hQproj s)).trans (A.projected k i t s).symm)
  have hSquare := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (U.continuous.comp he) (A.lift k i).continuous hSquareProj (0,0) hU0
  have hAgreement (t s : unitInterval) : U (t.val,s.val) = A.lift k i (t,s) := congrFun hSquare (t,s)
  have hGlobalSeam (t : ℝ) : U (t,1) = (γ : SL(2, ℝ)) • U (t,0) := by
    let L := fun a : ℝ => U (a,1)
    let R := fun a : ℝ => (γ : SL(2, ℝ)) • U (a,0)
    have hProj : π ∘ L = π ∘ R := by
      funext a
      change π (U (a,1)) = π ((γ : SL(2, ℝ)) • U (a,0))
      rw [show π ((γ : SL(2, ℝ)) • U (a,0)) = π (U (a,0)) from OrbitSurface.projection_smul Γ γ _,hU,hU]
      change M.map a (π (q 1)) = M.map a (π (q 0))
      rw [show q 1 = δ • q 0 from by simpa only [zero_add] using hDeck 0]
      exact congrArg (M.map a) (OrbitSurface.projection_smul Γ δ (q 0))
    have hStart : L 0 = R 0 := by
      change U (0,1) = (γ : SL(2, ℝ)) • U (0,0)
      rw [show U (0,1) = A.lift k i (0,1) from hAgreement 0 1,
        show U (0,0) = A.lift k i (0,0) from hAgreement 0 0]
      exact A.seam k i 0
    exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (U.continuous.comp (continuous_id.prodMk continuous_const))
      (continuous_const_smul _ |>.comp (U.continuous.comp (continuous_id.prodMk continuous_const)))
      hProj 0 hStart) t
  let L : C(ℝ × ℝ,ℍ) := ⟨fun p => P⁻¹ • U p,(continuous_const_smul _).comp U.continuous⟩
  have hCoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ((↑) : ℍ → ℂ) :=
    fun z => (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)).of_le le_top
  have hUComplex : ContDiff ℝ ∞ (fun p => (U p : ℂ)) := (hCoe.comp hUSmooth).contDiff
  have hLComplex : ContDiff ℝ ∞ (fun p => (L p : ℂ)) := contDiff_iff_contDiffAt.mpr
    (fun _ => contDiffAt_moebius_curve P⁻¹ hUComplex.contDiffAt)
  obtain ⟨a,b,ha,h⟩ := affine_of_original_straightening_deck_coordinates
    (A.trace i) P γ (A.deck_coordinates i)
  refine ⟨L,hLComplex,fun t s => congrArg (fun z : ℍ => P⁻¹ • z) (hAgreement t s),a,b,ha,?_⟩
  intro t
  have heL : P⁻¹ • ((γ : SL(2, ℝ)) • (P • L (t,0))) = L (t,1) := by
    change P⁻¹ • ((γ : SL(2, ℝ)) • (P • (P⁻¹ • U (t,0)))) = P⁻¹ • U (t,1)
    rw [smul_inv_smul,← hGlobalSeam t]
  have hh := h (L (t,0))
  rw [heL] at hh
  exact hh

end WP.Spectral.RelativeGeodesic
