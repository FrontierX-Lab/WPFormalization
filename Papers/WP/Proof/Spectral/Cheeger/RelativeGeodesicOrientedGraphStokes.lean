import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOrientedHalfPlaneStokes
import Mathlib.MeasureTheory.Group.Prod
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLocalRegularSide
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalSideAmbientRestriction
import Mathlib.Analysis.Convex.Topology

/-! Signed boundary flux in an original smooth graph-side chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Function MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

private def graphShear (g : ℝ → ℝ) (hg : Continuous g) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1,p.2 + g p.1)
  invFun p := (p.1,p.2 - g p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))

private theorem graphShear_measurePreserving (g : ℝ → ℝ) (hg : Continuous g) :
    MeasurePreserving (graphShear g hg) volume volume := by
  let S := graphShear g hg
  refine ⟨S.continuous.measurable,Measure.ext fun W hW => ?_⟩
  rw [Measure.map_apply S.continuous.measurable hW,Measure.volume_eq_prod,
    Measure.prod_apply (S.continuous.measurable hW),Measure.prod_apply hW]
  apply lintegral_congr
  intro x
  have hSlice : MeasurableSet (Prod.mk x ⁻¹' W) :=
    (measurable_const.prodMk measurable_id) hW
  have hMP : MeasurePreserving (fun y : ℝ => y + g x) volume volume :=
    measurePreserving_add_right volume (g x)
  have hMap := congrArg (fun μ : Measure ℝ => μ (Prod.mk x ⁻¹' W)) hMP.map_eq
  rw [Measure.map_apply hMP.measurable hSlice] at hMap
  exact hMap

private theorem graphShear_hasFDerivAt (g : ℝ → ℝ) (hg : Continuous g)
    (p : ℝ × ℝ) (hD : DifferentiableAt ℝ g p.1) :
    HasFDerivAt (graphShear g hg)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hD.hasFDerivAt.comp p hasFDerivAt_fst))

private theorem graphShear_flux_exterior_derivative
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hG : ContDiff ℝ 1 (deriv g))
    (A B : ℝ × ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (p : ℝ × ℝ) :
    let S := graphShear g hg.continuous
    let P (p : ℝ × ℝ) := A (S p) + deriv g p.1 * B (S p)
    let Q (p : ℝ × ℝ) := B (S p)
    fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1) =
      fderiv ℝ B (S p) (1,0) - fderiv ℝ A (S p) (0,1) := by
  dsimp only
  let S := graphShear g hg.continuous
  let P (p : ℝ × ℝ) := A (S p) + deriv g p.1 * B (S p)
  let Q (p : ℝ × ℝ) := B (S p)
  change fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1) =
    fderiv ℝ B (S p) (1,0) - fderiv ℝ A (S p) (0,1)
  have hDg := hg.differentiable (by norm_num) p.1
  have hDS := graphShear_hasFDerivAt g hg.continuous p hDg
  have hDA := (hA.differentiable one_ne_zero (S p)).hasFDerivAt.comp p hDS
  have hDB := (hB.differentiable one_ne_zero (S p)).hasFDerivAt.comp p hDS
  have hDG := (hG.differentiable one_ne_zero p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hDP := hDA.add (hDG.mul hDB)
  change HasFDerivAt P _ p at hDP
  change HasFDerivAt Q _ p at hDB
  rw [hDB.fderiv,hDP.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',add_apply,smul_apply,
    smul_eq_mul,map_zero,zero_add,add_zero,mul_zero,Function.comp_apply]
  have hSplit : ((1 : ℝ), fderiv ℝ g p.1 1) = (1,0) + deriv g p.1 • (0,1) := by
    rw [deriv]
    simp
  rw [hSplit,map_add,map_smul,smul_eq_mul]
  ring

/-- Stokes on the actual upper graph side, in its positive horizontal
orientation. Smooth changes of height carry the tangent term explicitly. -/
theorem oriented_upper_graph_side_stokes (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (A B : ℝ × ℝ → ℝ) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hAS : HasCompactSupport A) (hBS : HasCompactSupport B) :
    (∫ p in {p : ℝ × ℝ | g p.1 < p.2},
      fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)) =
      ∫ t : ℝ, A (t,g t) + deriv g t * B (t,g t) := by
  let S := graphShear g hg.continuous
  let H := (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
  let U := {p : ℝ × ℝ | g p.1 < p.2}
  let P (p : ℝ × ℝ) := A (S p) + deriv g p.1 * B (S p)
  let Q (p : ℝ × ℝ) := B (S p)
  have hS : ContDiff ℝ 1 S :=
    contDiff_fst.prodMk (contDiff_snd.add ((hg.of_le (by norm_num)).comp contDiff_fst))
  have hG : ContDiff ℝ 1 (deriv g) := by
    have H := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g from by simpa only [one_add_one_eq_two] using hg)).2.2
    exact H
  have hP : ContDiff ℝ 1 P :=
    (hA.comp hS).add ((hG.comp contDiff_fst).mul (hB.comp hS))
  have hQ : ContDiff ℝ 1 Q := hB.comp hS
  let G (p : ℝ × ℝ) := deriv g p.1
  have hPA : HasCompactSupport (A ∘ S) := hAS.comp_homeomorph S
  have hQS : HasCompactSupport (B ∘ S) := hBS.comp_homeomorph S
  have hPG : HasCompactSupport (G * (B ∘ S)) := HasCompactSupport.mul_left hQS
  have hPS : HasCompactSupport P := by
    change HasCompactSupport ((A ∘ S) + G * (B ∘ S))
    exact hPA.add hPG
  have hSide : S ⁻¹' U = H := by
    ext p
    change g p.1 < p.2 + g p.1 ↔ p ∈ (Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ)
    simp
  have hU : MeasurableSet U := (isOpen_lt (hg.continuous.comp continuous_fst) continuous_snd).measurableSet
  let F (p : ℝ × ℝ) := fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)
  have hInd : U.indicator F ∘ S = H.indicator (F ∘ S) := by
    funext p
    by_cases hp : p ∈ H
    · have hSp : S p ∈ U := by change p ∈ S ⁻¹' U; rwa [hSide]
      simp [hp,hSp]
    · have hSp : S p ∉ U := by change p ∉ S ⁻¹' U; rwa [hSide]
      simp [hp,hSp]
  have hMove : (∫ p in H, F (S p)) = ∫ p in U, F p := by
    rw [← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi),← integral_indicator hU]
    change (∫ p, (H.indicator (F ∘ S)) p) = _
    rw [← hInd]
    exact (graphShear_measurePreserving g hg.continuous).integral_comp S.measurableEmbedding _
  have hLocal := oriented_upper_side_stokes P Q hP hQ hPS hQS
  have hLocalEq :
      (∫ p in H, fderiv ℝ Q p (1,0) - fderiv ℝ P p (0,1)) = ∫ p in H, F (S p) :=
    integral_congr_ae (Filter.Eventually.of_forall (graphShear_flux_exterior_derivative g hg hG A B hA hB))
  have hPTrace : (fun t => P (t,0)) = fun t => A (t,g t) + deriv g t * B (t,g t) := by
    funext t
    change A (t,0 + g t) + deriv g t * B (t,0 + g t) = _
    rw [zero_add]
  change (∫ p in U, F p) = _
  rw [← hMove,← hLocalEq,hLocal,hPTrace]

/-- Near every original frontier point where the contour is one graph, the
actual regular side agrees with exactly one of the two graph sides. -/
theorem regular_open_cut_agrees_with_original_local_graph_side
    (D Ω : Set (ℝ × ℝ)) (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hΩ : IsOpen Ω) (g : ℝ → ℝ) (hg : Continuous g)
    (z : ℝ × ℝ) (hz : z ∈ Ω) (hzGraph : z.2 = g z.1)
    (hGraph : ∀ p ∈ Ω, p ∈ frontier D ↔ p.2 = g p.1) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ Ω ∧
      ((∀ p ∈ W, p ∈ D ↔ g p.1 < p.2) ∨
        (∀ p ∈ W, p ∈ D ↔ p.2 < g p.1)) := by
  let S := graphShear g hg
  let q := S.symm z
  let E := S ⁻¹' D
  have hq : q.2 = 0 := by
    change z.2 - g z.1 = 0
    exact sub_eq_zero.mpr hzGraph
  have hqΩ : q ∈ S ⁻¹' Ω := by
    change S (S.symm z) ∈ Ω
    rwa [S.apply_symm_apply]
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp (hΩ.preimage S.continuous) q hqΩ
  let I := Ioo (q.1 - r) (q.1 + r)
  let R := I ×ˢ Ioo (-r) r
  let U := I ×ˢ Ioo 0 r
  let L := I ×ˢ Ioo (-r) 0
  let F := I ×ˢ ({0} : Set ℝ)
  have hEqR : R = Metric.ball q r := by
    change Ioo (q.1-r) (q.1+r) ×ˢ Ioo (-r) r = _
    rw [← ball_prod_same q.1 q.2 r,Real.ball_eq_Ioo,Real.ball_eq_Ioo,hq,zero_sub,zero_add]
  have hR : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hqR : q ∈ R := hEqR ▸ Metric.mem_ball_self hr
  have hRΩ : R ⊆ S ⁻¹' Ω := hEqR ▸ hB
  have hPart : R = (U ∪ L) ∪ F := by
    ext p
    change (p.1 ∈ I ∧ -r < p.2 ∧ p.2 < r) ↔
      ((p.1 ∈ I ∧ 0 < p.2 ∧ p.2 < r) ∨ (p.1 ∈ I ∧ -r < p.2 ∧ p.2 < 0)) ∨ (p.1 ∈ I ∧ p.2 = 0)
    constructor
    · rintro ⟨hI,hL,hR⟩
      rcases lt_trichotomy p.2 0 with h | h | h
      · exact Or.inl (Or.inr ⟨hI,hL,h⟩)
      · exact Or.inr ⟨hI,h⟩
      · exact Or.inl (Or.inl ⟨hI,h,hR⟩)
    · rintro ((⟨hI,h0,hR⟩ | ⟨hI,hL,h0⟩) | ⟨hI,h0⟩)
      · exact ⟨hI,by linarith,hR⟩
      · exact ⟨hI,hL,by linarith⟩
      · exact ⟨hI,by linarith,by linarith⟩
  have hU : IsPreconnected U := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hL : IsPreconnected L := ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have hUF : Disjoint U F := disjoint_left.mpr (fun p hp hf => hp.2.1.ne' hf.2)
  have hLF : Disjoint L F := disjoint_left.mpr (fun p hp hf => hp.2.2.ne hf.2)
  obtain ⟨hE,hEreg,hFront⟩ := regular_open_pullback_frontier S S.continuous S.isOpenMap D hD hReg
  change frontier E = S ⁻¹' frontier D at hFront
  have hFE : R ∩ frontier E = F := by
    rw [hFront]
    ext p
    simp only [mem_inter_iff,mem_preimage]
    have hG (hp : p ∈ R) : S p ∈ frontier D ↔ p.2 = 0 := by
      rw [hGraph (S p) (hRΩ hp)]
      change p.2 + g p.1 = g p.1 ↔ _
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨hp,hf⟩
      exact ⟨hp.1,(hG hp).mp hf⟩
    · rintro ⟨hp,h0⟩
      have hpR : p ∈ R := ⟨hp,by simpa only [mem_Ioo,show p.2 = 0 from h0,neg_lt_zero] using And.intro hr hr⟩
      exact ⟨hpR,(hG hpR).mpr h0⟩
  have hF : F.Nonempty := ⟨q,hqR.1,hq⟩
  have hApproach : F ⊆ closure U := by
    change F ⊆ closure (I ×ˢ Ioo (0 : ℝ) r)
    rw [closure_prod_eq,closure_Ioo (ne_of_lt hr)]
    rintro p ⟨hp,h0⟩
    exact ⟨subset_closure hp,by simpa only [mem_Icc,show p.2 = 0 from h0,le_refl,true_and] using hr.le⟩
  obtain hSide | hSide := regular_open_cut_selects_one_local_side hE hEreg hR hPart hU hL hUF hLF hFE hF hApproach
  all_goals
    let W := S.symm ⁻¹' R
    have hW : IsOpen W := hR.preimage S.symm.continuous
    have hzW : z ∈ W := hqR
    have hWΩ : W ⊆ Ω := by
      intro p hp
      have h := hRΩ (show S.symm p ∈ R from hp)
      simpa only [mem_preimage,S.apply_symm_apply] using h
    refine ⟨W,hW,hzW,hWΩ,?_⟩
    have hPush (p : ℝ × ℝ) (hp : p ∈ W) : p ∈ D ↔ S.symm p ∈ E ∩ R := by
      simp only [E,mem_inter_iff,mem_preimage,S.apply_symm_apply]
      exact ⟨fun h => ⟨h,hp⟩,fun h => h.1⟩
  · apply Or.inl
    intro p hp
    rw [hPush p hp,hSide.1]
    have hpr : S.symm p ∈ R := hp
    change (p.1 ∈ I ∧ 0 < p.2 - g p.1 ∧ p.2 - g p.1 < r) ↔ _
    exact ⟨fun h => sub_pos.mp h.2.1,fun h => ⟨hpr.1,sub_pos.mpr h,hpr.2.2⟩⟩
  · apply Or.inr
    intro p hp
    rw [hPush p hp,hSide.1]
    have hpr : S.symm p ∈ R := hp
    change (p.1 ∈ I ∧ -r < p.2 - g p.1 ∧ p.2 - g p.1 < 0) ↔ _
    exact ⟨fun h => sub_neg.mp h.2.2,fun h => ⟨hpr.1,hpr.2.1,sub_neg.mpr h⟩⟩

end WP.Spectral.RelativeGeodesic
