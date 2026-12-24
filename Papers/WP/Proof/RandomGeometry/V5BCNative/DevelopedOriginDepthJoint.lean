import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedLeafAreaError

/-! The actual full-area vertical depth varies measurably with the
surface and can be used in the joint area-point and leaf-time law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

local instance instMeasurableSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization_2 : MeasurableSpace SL(2,ℝ) := borel SL(2,ℝ)
local instance instBorelSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization_2 : BorelSpace SL(2,ℝ) := ⟨rfl⟩

/-- The original vertical depth is jointly Borel. A rational higher
level is tested in the original measurable height-selected domain. -/
theorem measurable_finiteOriginVerticalDepth_joint (F : ClassicalFiniteGeometrySource) :
    Measurable (fun x : StrictFiniteTree 0 × ℍ => finiteOriginVerticalDepth F x.1 x.2) := by
  let X := StrictFiniteTree 0 × ℍ
  let P (x : X) := finiteOriginUnitFrame x.1 (F.realize x.1)
  let w (x : X) := (P x)⁻¹ • finiteOriginLift F x
  let bottom (x : X) := originRedHeight (F.realize x.1).cusps.lift.group (P x) (w x).re
  have hP : Measurable P := (measurable_finiteOriginUnitFrame F).comp measurable_fst
  have hw : Measurable w := hP.inv.smul (measurable_finiteOriginLift F)
  have hReal : Measurable (fun x : X => (w x).re) := UpperHalfPlane.continuous_re.measurable.comp hw
  have hBottom : Measurable bottom := by
    apply measurable_of_Iio
    intro y
    let Q := {q : ℚ // 0 < (q:ℝ)}
    let probe (q : Q) (x : X) : ℍ := ⟨⟨(w x).re,(q.val:ℝ)⟩,q.property⟩
    let A (q : Q) : Set X := {x | (q.val:ℝ) < y ∧
      P x • probe q x ∈ originSectionRegion (F.realize x.1).cusps.lift.group (P x)}
    have hProbe (q : Q) : Measurable (probe q) := by
      apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
      exact Complex.measurableEquivRealProd.symm.measurable.comp (hReal.prodMk measurable_const)
    have hA (q : Q) : MeasurableSet (A q) := by
      have hConst : MeasurableSet {x : X | (q.val:ℝ) < y} :=
        measurableSet_lt measurable_const measurable_const
      exact hConst.inter ((measurable_fst.prodMk (hP.smul (hProbe q)))
        (measurableSet_finiteOriginSectionRegion F))
    have hEq : bottom ⁻¹' Iio y = ⋃ q : Q, A q := by
      ext x
      rw [mem_iUnion]
      change bottom x < y ↔ ∃ q : Q, x ∈ A q
      let R := F.realize x.1
      let Γ := R.cusps.lift.group
      let : DiscreteTopology Γ := R.cusps.discrete
      let : IsCancelSMul Γ ℍ := R.cusps.free
      obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive x.1 R
      have hx : (w x).re ∈ Ico 0 1 := (finiteOriginLift_mem_originSection F x).1
      have hNonneg : 0 ≤ bottom x := originRedHeight_nonnegative Γ (P x) p hp hForm _
      constructor
      · intro hy
        obtain ⟨q,hq,hqy⟩ := exists_rat_btwn hy
        let q' : Q := ⟨q,hNonneg.trans_lt hq⟩
        exact ⟨q',hqy,originSectionRegion_of_above_redHeight Γ (P x) p hp hForm hx hq⟩
      · rintro ⟨q,hqy,hSection⟩
        let z := probe q x
        have hs (a : Γ) : (P x)⁻¹ • (a • (P x • z)) = inFrame (P x) (a : SL(2,ℝ)) • z := by
          simp only [inFrame,mul_smul]
          rfl
        have hCell : z ∈ originHeightCell Γ (P x) := by
          intro a
          rw [←hs]
          have ha : ((P x)⁻¹ • (a • (P x • z))).im ≤ ((P x)⁻¹ • (P x • z)).im :=
            hSection.2.1 a
          simpa only [inv_smul_smul] using ha
        have hBound : bottom x ≤ (q.val:ℝ) :=
          (originHeightCell_mem_iff_redHeight Γ (P x) p hp hForm z).mp hCell
        exact hBound.trans_lt hqy
    rw [hEq]
    exact MeasurableSet.iUnion hA
  exact (Real.measurable_log.comp (UpperHalfPlane.continuous_im.measurable.comp hw)).sub
    (Real.measurable_log.comp hBottom)

/-- The area side of a joint leaf-time sample can be tested by any Borel
function of the code and the actual area point. -/
theorem fullAreaLeafTime_joint_area_superlevel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ)
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime)
    (depth : Ω × ℍ → ℝ) (hDepth : Measurable depth) (d : ℝ) :
    let ρ := WP.V5.Brownian.fullAreaLeafTimeKernel Γ hΓ times contourTime
    (P ⊗ₘ ρ) {w | d < depth (w.1,w.2.2)} =
      ∫⁻ ω, (fullAreaUpstairsKernel (Γ ω)) {z | d < depth (ω,z)} ∂P := by
  intro ρ
  let : IsMarkovKernel ρ := WP.V5.Brownian.fullAreaLeafTimeKernel_isMarkov Γ hΓ times hTimes
    contourTime hContour
  let A : Set (Ω × (I × ℍ)) := {w | d < depth (w.1,w.2.2)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (hDepth.comp (measurable_fst.prodMk measurable_snd.snd))
  change (P ⊗ₘ ρ) A = _
  rw [Measure.compProd_apply hA]
  apply lintegral_congr
  intro ω
  have hTime := WP.V5.Brownian.measurable_nearestLeafTime (fun _ : ℍ => times ω)
    (fun z => contourTime (ω,z)) (fun _ => measurable_const)
    (hContour.comp (measurable_const.prodMk measurable_id))
  have hPair : Measurable (fun z : ℍ =>
      (WP.V5.Brownian.nearestLeafTime (times ω) (contourTime (ω,z)),z)) :=
    hTime.prodMk measurable_id
  have hSec : MeasurableSet (Prod.mk ω ⁻¹' A) :=
    (measurable_const.prodMk measurable_id) hA
  rw [WP.V5.Brownian.fullAreaLeafTimeKernel_apply Γ hΓ times hTimes contourTime hContour ω]
  exact Measure.map_apply hPair hSec

/-- The same vertical depth tail holds in the literal joint sample of a
surface, its nearest-leaf time, and its original physical area point. -/
theorem finiteOrigin_actual_fullAreaLeafTime_depth_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ClassicalFiniteGeometrySource) (tree : Ω → StrictFiniteTree 0)
    (hTree : Measurable tree) {n : ℕ}
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    let Γ := finiteCofiniteGroup F ∘ tree
    let hΓ := (measurable_finiteCofiniteGroup F).comp hTree
    let ρ := WP.V5.Brownian.fullAreaLeafTimeKernel Γ hΓ times contourTime
    ∀ d ≥ 0, (P ⊗ₘ ρ) {w | d < finiteOriginVerticalDepth F (tree w.1) w.2.2} =
      ENNReal.ofReal (Real.exp (-d)) := by
  intro Γ hΓ ρ d hd
  let f (q : Ω × ℍ) : StrictFiniteTree 0 × ℍ := (tree q.1,q.2)
  let V := (fun q : StrictFiniteTree 0 × ℍ => finiteOriginVerticalDepth F q.1 q.2) ∘ f
  have hf : Measurable f := ((hTree.comp measurable_fst :
    Measurable (fun q : Ω × ℍ => tree q.1))).prodMk measurable_snd
  have hV : Measurable V := (measurable_finiteOriginVerticalDepth_joint F).comp hf
  change (P ⊗ₘ ρ) {w | d < V (w.1,w.2.2)} = _
  have hE := fullAreaLeafTime_joint_area_superlevel P Γ hΓ times hTimes contourTime hContour
    V hV d
  calc
    _ = ∫⁻ ω, (fullAreaUpstairsKernel (Γ ω)) {z | d < V (ω,z)} ∂P := hE
    _ = ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (-d)) ∂P := by
      apply lintegral_congr
      intro ω
      change (fullAreaUpstairsKernel (finiteCofiniteGroup F (tree ω)))
        {z : ℍ | d < finiteOriginVerticalDepth F (tree ω) z} = _
      exact (finiteOrigin_actual_fullArea_vertical_depth_law F (tree ω)).2.2 d hd
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

/-- In the original annealed area-to-leaf estimate, the full-area
point depth is now the actual one. Only the leaf-side depth bound
and the remaining geometric distance comparison are supplied. -/
theorem actual_leafTime_annealed_distance_with_original_area_depth
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (hTree : ∀ n, Measurable (tree n))
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leafRepresentative : ∀ n, Ω n → I → ℍ)
    (W : ∀ n, Ω n × (I × ℍ) → ℝ) (good : ∀ n, Set (Ω n × (I × ℍ))) :
    let Γ n := finiteCofiniteGroup F ∘ tree n
    let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let ρ n := WP.V5.Brownian.fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    letI (n : ℕ) := WP.V5.Brownian.fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n)
      (hTimes n) (contourTime n) (hContour n)
    let μ n := P n ⊗ₘ ρ n
    let D (n : ℕ) (w : Ω n × (I × ℍ)) := orbitDistance (Γ n w.1).val w.2.2
      (leafRepresentative n w.1 w.2.1)
    let V (n : ℕ) (w : Ω n × (I × ℍ)) := finiteOriginVerticalDepth F (tree n w.1) w.2.2
    Tendsto (fun n => μ n (good n)ᶜ) atTop (𝓝 0) →
    (∀ n (d : ℝ), 0 ≤ d → μ n {w | d < W n w} ≤ ENNReal.ofReal (Real.exp (-d))) →
    (∀ n w, w ∈ good n → D n w ≤ V n w + W n w + 18 * (Real.log ((n:ℝ)+1))^2) →
    ∀ ε > (0:ℝ), Tendsto (fun n => μ n {w | ε < (((n+1:ℕ):ℝ)) ^ (-(1/4):ℝ) * D n w}) atTop (𝓝 0) := by
  intro Γ hΓ ρ μ D V hGood hW hD
  exact actual_leafTime_annealed_distance_of_developed_depths P Γ hΓ times hTimes contourTime hContour
    leafRepresentative V W good hGood
    (fun n d hd => (finiteOrigin_actual_fullAreaLeafTime_depth_tail (P n) F (tree n)
      (hTree n) (times n) (hTimes n) (contourTime n) (hContour n) d hd).le)
    hW hD

end WP.V5.Brownian.BC
