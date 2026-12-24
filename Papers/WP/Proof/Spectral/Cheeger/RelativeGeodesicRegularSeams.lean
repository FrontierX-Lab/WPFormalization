import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCollarSeamChoice
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Regular radii within the actual physical collars used to close the
relative interface of a finite cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "K" => ConnectedComponents (boundary Γ C)
local notation "i" k:max => boundaryComponentLift Δ F hs hd z hz k
local notation "chart" k:max => actualCutLiftFermiChart Δ (i k).val.1.val (i k).val.2
local notation "ell" k:max => finiteCutBoundaryPeriod Δ F hs hd z hz k
local notation "width" k:max => Real.arsinh (1 / Real.sinh (ell k / 2))
local notation "cuff" k:max => OrbitSurface.projection Γ '' axisLift Δ (i k).val.1.val (i k).val.2

private theorem finiteCut_curve_local_smooth_fermi_for_lift (k : K) (p : ℝ → OrbitSurface Γ)
    (t : ℝ) (q : ℝ → ℍ) (hqEq : p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ q)
    {S : Set ℝ} (htS : t ∈ S)
    (hqSmooth : ∀ s ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) (fun a => (q a : ℂ)) s)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k)) :
    ∃ (u v : ℝ → ℝ), (∀ s ∈ S, ContDiffAt ℝ (⊤ : ℕ∞) u s ∧ ContDiffAt ℝ (⊤ : ℕ∞) v s) ∧
      p =ᶠ[𝓝 t] (fun s => OrbitSurface.projection Γ ((chart k).symm (u s, v s))) ∧
      (fun s => infDist (p s) (cuff k)) =ᶠ[𝓝 t] (fun s => |u s|) ∧ u t ≠ 0 := by
  let π := OrbitSurface.projection Γ
  let j := i k
  let χ := chart k
  let A := actualCutLiftFrame Δ j.val.1.val j.val.2
  let w := width k
  have ht : p t ∈ {x | infDist x (cuff k) < w} := hNear.2
  rw [← actual_child_lift_tube_image Δ F z j.val.1.val j.val.2 w] at ht
  obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := ht
  have hv' : |v.1| < w := hv
  obtain ⟨η, hη⟩ := (OrbitSurface.projection_eq_iff Γ (q t) (χ.symm v)).mp
    (hqEq.self_of_nhds.symm.trans he.symm)
  let q' (s : ℝ) := (η : SL(2, ℝ)) • q s
  let A' : SL(2, ℝ) := A⁻¹ * (η : SL(2, ℝ))
  let Q (s : ℝ) := ((A' • q s).re, (A' • q s).im)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A'
  have hg : 0 < g.val.det := by simp [g]
  have hQ (a : ℝ) (ha : a ∈ S) : ContDiffAt ℝ (⊤ : ℕ∞) Q a := by
    have hm : ContDiffAt ℝ (⊤ : ℕ∞) (moebiusComplex g) (q a : ℂ) :=
      ((UpperHalfPlane.analyticAt_smul hg (q a)).contDiffAt
        (n := (⊤ : ℕ∞))).restrict_scalars ℝ
    convert Complex.equivRealProdCLM.contDiff.contDiffAt.comp a (hm.comp a (hqSmooth a ha)) using 1
    funext s
    exact (moebiusPlane_actual A' (q s)).symm
  have hCoord (s : ℝ) :
      ((fermiCoordinates (A' • q s)).1, (fermiCoordinates (A' • q s)).2 / ell k) =
        χ (q' s) := by
    have hb := actualCutLiftFermiChart_symm_frame Δ j.val.1.val j.val.2 (χ (q' s))
    change χ.symm (χ (q' s)) = A • fermiPoint (χ (q' s)).1 (ell k * (χ (q' s)).2) at hb
    rw [χ.symm_apply_apply] at hb
    have hx : A' • q s = fermiPoint (χ (q' s)).1 (ell k * (χ (q' s)).2) :=
      calc
        A' • q s = A⁻¹ • q' s := mul_smul _ _ _
        _ = A⁻¹ • (A • fermiPoint (χ (q' s)).1 (ell k * (χ (q' s)).2)) :=
          congrArg (fun v : ℍ => A⁻¹ • v) hb
        _ = _ := inv_smul_smul A _
    rw [hx, fermiCoordinates_point]
    exact Prod.ext rfl (mul_div_cancel_left₀ _ (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k).ne')
  let u (s : ℝ) := (χ (q' s)).1
  let v' (s : ℝ) := (χ (q' s)).2
  let b (s : ℝ) := Real.arsinh ((Q s).1 / (Q s).2)
  have hB (a : ℝ) (ha : a ∈ S) : ContDiffAt ℝ (⊤ : ℕ∞) b a :=
    ((hQ a ha).fst.div (hQ a ha).snd (A' • q a).im_pos.ne').arsinh
  have hu (a : ℝ) (ha : a ∈ S) : ContDiffAt ℝ (⊤ : ℕ∞) u a :=
    (hB a ha).congr_of_eventuallyEq
      (Eventually.of_forall fun s => (congrArg Prod.fst (hCoord s)).symm)
  have hAngle (a : ℝ) (ha : a ∈ S) : ContDiffAt ℝ (⊤ : ℕ∞) v' a := by
    have hsmooth : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun s => (Real.log (Q s).2 + Real.log (Real.cosh (b s))) / ell k) a :=
      (((hQ a ha).snd.log (A' • q a).im_pos.ne').add
        ((hB a ha).cosh.log (Real.cosh_pos (b a)).ne')).div_const _
    exact hsmooth.congr_of_eventuallyEq
      (Eventually.of_forall fun s => (congrArg Prod.snd (hCoord s)).symm)
  have hProj : p =ᶠ[𝓝 t] (fun s => π (χ.symm (u s, v' s))) := by
    filter_upwards [hqEq] with s hsProj
    change p s = π (χ.symm (χ (q' s)))
    rw [χ.symm_apply_apply]
    exact hsProj.trans (OrbitSurface.projection_smul Γ η _).symm
  have hvDist : infDist (p t) (cuff k) = |v.1| := by
    have hh : π (χ.symm v) = p t := he
    rw [← hh]
    exact finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k v hv'
  have hValue : (χ (q' t)).1 = v.1 := by
    change q' t = χ.symm v at hη
    rw [hη, χ.apply_symm_apply]
  have hu0 : u t ≠ 0 := fun h => by
    have heq : |v.1| = 0 := by rw [← hValue, show (χ (q' t)).1 = 0 from h, abs_zero]
    exact hNear.1.ne' (hvDist.trans heq)
  have hValid : ∀ᶠ s in 𝓝 t, |u s| < w := by
    apply ((hu t htS).continuousAt.abs).eventually_lt_const
    change |(χ (q' t)).1| < w
    rw [hValue]
    exact hv'
  refine ⟨u, v', fun a ha => ⟨hu a ha, hAngle a ha⟩, hProj, ?_, hu0⟩
  filter_upwards [hProj, hValid] with s hps hsValid
  rw [hps]
  exact finiteCut_cuff_distance_eq_radial Δ F hs hd z hz k (u s, v' s) hsValid

private theorem finiteCut_curve_local_smooth_fermi (k : K) (p : ℝ → OrbitSurface Γ)
    (t : ℝ) (hp : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k)) :
    ∃ (u v : ℝ → ℝ), ContDiffAt ℝ (⊤ : ℕ∞) u t ∧ ContDiffAt ℝ (⊤ : ℕ∞) v t ∧
      p =ᶠ[𝓝 t] (fun s => OrbitSurface.projection Γ ((chart k).symm (u s, v s))) ∧
      (fun s => infDist (p s) (cuff k)) =ᶠ[𝓝 t] (fun s => |u s|) ∧ u t ≠ 0 := by
  obtain ⟨q, hqEq, hqSmooth, _⟩ := hp
  have hAt (a : ℝ) (ha : a ∈ ({t} : Set ℝ)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun b => (q b : ℂ)) a := by
    rwa [mem_singleton_iff.mp ha]
  obtain ⟨u, v, hu, hProj, hd, h0⟩ :=
    finiteCut_curve_local_smooth_fermi_for_lift Δ F hs hd z hz k p t q hqEq
      (by simp : t ∈ ({t} : Set ℝ)) hAt hNear
  exact ⟨u, v, (hu t (mem_singleton t)).1, (hu t (mem_singleton t)).2, hProj, hd, h0⟩

/-- Away from the waist and within the standard collar, actual metric
distance along a regular curve is differentiable. -/
theorem finiteCut_cuff_distance_differentiableAt (k : K) (p : ℝ → OrbitSurface Γ)
    (t : ℝ) (hp : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k)) :
    DifferentiableAt ℝ (fun s => infDist (p s) (cuff k)) t := by
  obtain ⟨u, _, hu, _, _, hd, h0⟩ :=
    finiteCut_curve_local_smooth_fermi Δ F hs hd z hz k p t hp hNear
  exact ((hu.abs h0).congr_of_eventuallyEq hd).differentiableAt (by simp)

/-- The local trace of a curve in genuine Fermi coordinates, parametrized
by the metric distance to the cuff. -/
def LocalFermiCuffGraph (k : K) (p : ℝ → OrbitSurface Γ) (t : ℝ) : Prop :=
    ∃ (σ : ℝ) (g : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) g (infDist (p t) (cuff k)) ∧
      (p =ᶠ[𝓝 t] (fun s =>
        let d := infDist (p s) (cuff k)
        OrbitSurface.projection Γ ((chart k).symm (σ * d, g d)))) ∧
      ∃ inv : ℝ → ℝ, ContinuousAt inv (infDist (p t) (cuff k)) ∧
        inv (infDist (p t) (cuff k)) = t ∧
        ∀ᶠ r in 𝓝 (infDist (p t) (cuff k)),
          infDist (p (inv r)) (cuff k) = r ∧
          p (inv r) = OrbitSurface.projection Γ ((chart k).symm (σ * r, g r))

/-- A transverse crossing of an actual cuff seam is locally a smooth
graph of the Fermi angle over the inward distance. -/
theorem finiteCut_cuff_transverse_local_graph (k : K) (p : ℝ → OrbitSurface Γ)
    (t : ℝ) (hp : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hDeriv : deriv (fun s => infDist (p s) (cuff k)) t ≠ 0) :
    LocalFermiCuffGraph Δ F hs hd z hz k p t := by
  let d (s : ℝ) := infDist (p s) (cuff k)
  obtain ⟨u, v, hu, hv, hProj, huDist, h0⟩ :=
    finiteCut_curve_local_smooth_fermi Δ F hs hd z hz k p t hp hNear
  have hD : ContDiffAt ℝ (⊤ : ℕ∞) d t := (hu.abs h0).congr_of_eventuallyEq huDist
  have hE := (hD.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hDeriv
  let inv := hD.localInverse hE (by simp)
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) inv (d t) := hD.to_localInverse hE (by simp)
  have hinvT : inv (d t) = t := hD.localInverse_apply_image hE (by simp)
  have hInv : ∀ᶠ s in 𝓝 t, inv (d s) = s :=
    (hD.hasStrictFDerivAt' hE (by simp)).eventually_left_inverse ..
  have hAngle : ContDiffAt ℝ (⊤ : ℕ∞) (v ∘ inv) (d t) := by
    apply ContDiffAt.comp _ _ hinv
    rwa [hinvT]
  have hSign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ s in 𝓝 t, u s = σ * |u s| := by
    rcases lt_or_gt_of_ne h0 with hNeg | hPos
    · refine ⟨-1, Or.inr rfl, ?_⟩
      filter_upwards [hu.continuousAt.eventually_lt_const hNeg] with s hs
      rw [abs_of_neg hs, neg_one_mul, neg_neg]
    · refine ⟨1, Or.inl rfl, ?_⟩
      filter_upwards [hu.continuousAt.eventually_const_lt hPos] with s hs
      rw [abs_of_pos hs, one_mul]
  obtain ⟨σ, hσ, hSign⟩ := hSign
  have hGraph : p =ᶠ[𝓝 t] (fun s =>
      OrbitSurface.projection Γ ((chart k).symm (σ * d s, v (inv (d s))))) := by
    filter_upwards [hProj, huDist, hInv, hSign] with s hP hDis hI hS
    rw [hP, hI]
    change d s = |u s| at hDis
    rw [hS, ← hDis]
  refine ⟨σ, v ∘ inv, hσ, hAngle, hGraph, inv, hinv.continuousAt, hinvT, ?_⟩
  have hRight : ∀ᶠ r in 𝓝 (d t), d (inv r) = r :=
    (hD.hasStrictFDerivAt' hE (by simp)).eventually_right_inverse ..
  have hApproach : Tendsto inv (𝓝 (d t)) (𝓝 t) := by
    simpa only [hinvT] using
      (show Tendsto inv (𝓝 (d t)) (𝓝 (inv (d t))) from hinv.continuousAt)
  have hNearGraph : ∀ᶠ r in 𝓝 (d t), p (inv r) =
      OrbitSurface.projection Γ ((chart k).symm (σ * d (inv r), v (inv (d (inv r))))) :=
    hApproach.eventually hGraph
  filter_upwards [hRight, hNearGraph] with r hr h
  exact ⟨hr, by simpa only [hr, Function.comp_apply] using h⟩

/-- The same physical graph with one neighborhood on which the angle is
smooth at every radius. -/
def SmoothLocalFermiCuffGraph (k : K) (p : ℝ → OrbitSurface Γ) (t : ℝ) : Prop :=
    let d (s : ℝ) := infDist (p s) (cuff k)
    let r := d t
    ∃ (σ : ℝ) (g inv : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ᶠ a in 𝓝 r, ContDiffAt ℝ (⊤ : ℕ∞) g a) ∧
      (p =ᶠ[𝓝 t] (fun s =>
        OrbitSurface.projection Γ ((chart k).symm (σ * d s, g (d s))))) ∧
      ContinuousAt inv r ∧ inv r = t ∧
      ∀ᶠ a in 𝓝 r, d (inv a) = a ∧
        p (inv a) = OrbitSurface.projection Γ ((chart k).symm (σ * a, g a))

theorem SmoothLocalFermiCuffGraph.toLocalFermiCuffGraph
    {k : K} {p : ℝ → OrbitSurface Γ} {t : ℝ}
    (h : SmoothLocalFermiCuffGraph Δ F hs hd z hz k p t) :
    LocalFermiCuffGraph Δ F hs hd z hz k p t := by
  obtain ⟨σ, g, inv, hσ, hg, hP, hC, h0, hInv⟩ := h
  exact ⟨σ, g, hσ, hg.self_of_nhds, hP, inv, hC, h0, hInv⟩

/-- The old transverse interface has a single smooth Fermi angular graph
on a whole radial neighborhood, even when its local lifts were originally
given point by point. -/
theorem finiteCut_cuff_transverse_smooth_graph (k : K) (p : ℝ → OrbitSurface Γ)
    (t : ℝ) (hReg : ∀ᶠ s in 𝓝 t, regularOrbitCurveAt Γ p s)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hDeriv : deriv (fun s => infDist (p s) (cuff k)) t ≠ 0) :
    SmoothLocalFermiCuffGraph Δ F hs hd z hz k p t := by
  let d (s : ℝ) := infDist (p s) (cuff k)
  obtain ⟨q, hqP, hq⟩ := regularOrbitCurve_smooth_lift_near Γ p t hReg
  let S := {s : ℝ | ContDiffAt ℝ (⊤ : ℕ∞) (fun a => (q a : ℂ)) s}
  have htS : t ∈ S := hq.self_of_nhds
  obtain ⟨u, v, hUV, hProj, hUd, hU0⟩ :=
    finiteCut_curve_local_smooth_fermi_for_lift Δ F hs hd z hz k p t q hqP htS
      (fun _ hs => hs) hNear
  have hUG : ∀ᶠ s in 𝓝 t, u s ≠ 0 :=
    (hUV t htS).1.continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds (show u t ∉ ({0} : Set ℝ) from hU0))
  have hClaims : ∀ᶠ s in 𝓝 t, s ∈ S ∧ d s = |u s| ∧ u s ≠ 0 := hq.and (hUd.and hUG)
  obtain ⟨W, hWSub, hW, htW⟩ := _root_.mem_nhds_iff.mp hClaims
  have hDS : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (⊤ : ℕ∞) d s := by
    filter_upwards [hW.mem_nhds htW] with s hs
    have hEq : d =ᶠ[𝓝 s] fun a => |u a| :=
      (show ∀ᶠ a in 𝓝 s, a ∈ W from hW.mem_nhds hs).mono fun a ha => (hWSub ha).2.1
    exact (((hUV s (hWSub hs).1).1).abs (hWSub hs).2.2).congr_of_eventuallyEq hEq
  obtain ⟨inv, hInvT, hLeft, hRight⟩ := exists_smooth_local_inverse_neighborhood hDS hDeriv
  have hInvC : ContinuousAt inv (d t) := hRight.self_of_nhds.2.continuousAt
  have hApproach : Tendsto inv (𝓝 (d t)) (𝓝 t) := by
    simpa only [hInvT] using (show Tendsto inv (𝓝 (d t)) (𝓝 (inv (d t))) from hInvC)
  have hG : ∀ᶠ a in 𝓝 (d t), ContDiffAt ℝ (⊤ : ℕ∞) (v ∘ inv) a := by
    filter_upwards [hRight, hApproach.eventually hq] with a ha hqA
    exact ((hUV (inv a) hqA).2).comp a ha.2
  have hSign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ s in 𝓝 t, u s = σ * |u s| := by
    rcases lt_or_gt_of_ne hU0 with hNeg | hPos
    · refine ⟨-1, Or.inr rfl, ?_⟩
      filter_upwards [(hUV t htS).1.continuousAt.eventually_lt_const hNeg] with s hs
      rw [abs_of_neg hs, neg_one_mul, neg_neg]
    · refine ⟨1, Or.inl rfl, ?_⟩
      filter_upwards [(hUV t htS).1.continuousAt.eventually_const_lt hPos] with s hs
      rw [abs_of_pos hs, one_mul]
  obtain ⟨σ, hσ, hSign⟩ := hSign
  have hGraph : p =ᶠ[𝓝 t] (fun s =>
      OrbitSurface.projection Γ ((chart k).symm (σ * d s, v (inv (d s))))) := by
    filter_upwards [hProj, hUd, hLeft, hSign] with s hP hD hI hS
    rw [hP, hI]
    change d s = |u s| at hD
    rw [hS, ← hD]
  refine ⟨σ, v ∘ inv, inv, hσ, hG, hGraph, hInvC, hInvT, ?_⟩
  filter_upwards [hRight, hApproach.eventually hGraph] with a ha hpa
  exact ⟨ha.1, by simpa only [ha.1, Function.comp_apply] using hpa⟩

/-- A local Fermi graph of an immersed physical curve cannot have zero
radial derivative at its center. Otherwise both physical coordinates of
a genuine lift would have zero velocity. -/
theorem finiteCut_cuff_deriv_ne_zero_of_local_graph
    (k : K) (p : ℝ → OrbitSurface Γ) (t : ℝ) (hReg : regularOrbitCurveAt Γ p t)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t) :
    deriv (fun s => infDist (p s) (cuff k)) t ≠ 0 := by
  let d (s : ℝ) := infDist (p s) (cuff k)
  obtain ⟨u, _, hu, _, _, hUd, hU0⟩ :=
    finiteCut_curve_local_smooth_fermi Δ F hs hd z hz k p t hReg hNear
  have hD : ContDiffAt ℝ (⊤ : ℕ∞) d t := (hu.abs hU0).congr_of_eventuallyEq hUd
  obtain ⟨σ, g, _, hg, hProj, _⟩ := hGraph
  let a (r : ℝ) := (σ * r, g r)
  let Fermi (r : ℝ) := (chart k).symm (a r)
  let q := Fermi ∘ d
  have ha : ContDiffAt ℝ (⊤ : ℕ∞) a (d t) :=
    (contDiff_const.mul contDiff_id).contDiffAt.prodMk hg
  let A := actualCutLiftFrame Δ (i k).val.1.val (i k).val.2
  have hFermi : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => (Fermi r : ℂ)) (d t) := by
    convert ((contDiff_actual_fermi_lift A (ell k)).contDiffAt).comp (d t) ha using 1
    funext r
    exact congrArg UpperHalfPlane.coe
      (actualCutLiftFermiChart_symm_frame Δ (i k).val.1.val (i k).val.2 (a r))
  have hq : ContinuousAt q t :=
    UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
      (hFermi.continuousAt.comp hD.continuousAt)
  have hqDeriv := regularOrbitCurveAt_lift_deriv_ne_zero Γ p t hReg hProj hq
  intro hZero
  have hD0 : HasDerivAt d 0 t := hZero ▸ (hD.differentiableAt (by simp)).hasDerivAt
  have hQ0 : HasDerivAt ((fun r => (Fermi r : ℂ)) ∘ d) (0 : ℂ) t := by
    simpa only [zero_smul] using
      ((hFermi.differentiableAt (by simp)).hasDerivAt.scomp t hD0)
  change deriv ((fun r => (Fermi r : ℂ)) ∘ d) t ≠ 0 at hqDeriv
  exact hqDeriv hQ0.deriv

/-- A regular old trace on an actual strip already gives the smooth
neighborhood graph from its original pointwise Fermi graph data. -/
theorem finiteCut_smooth_graph_of_local_fermi_graph
    (k : K) (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hReg : ∀ᶠ s in 𝓝 t, regularOrbitCurveAt Γ p s)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t) :
    SmoothLocalFermiCuffGraph Δ F hs hd z hz k p t :=
  finiteCut_cuff_transverse_smooth_graph Δ F hs hd z hz k p t hReg hNear
    (finiteCut_cuff_deriv_ne_zero_of_local_graph Δ F hs hd z hz k p t hReg.self_of_nhds hNear hGraph)

/-- The actual graph together with a certificate about its chosen
angular function. The same witness must be retained by the chart. -/
def LocalFermiCuffGraphWithAngle (P : (ℝ → ℝ) → Prop) (k : K)
    (p : ℝ → OrbitSurface Γ) (t : ℝ) : Prop :=
    let d (s : ℝ) := infDist (p s) (cuff k)
    let r := d t
    ∃ (σ : ℝ) (g inv : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧
      ContDiffAt ℝ (⊤ : ℕ∞) g r ∧
      (p =ᶠ[𝓝 t] (fun s =>
        OrbitSurface.projection Γ ((chart k).symm (σ * d s, g (d s))))) ∧
      ContinuousAt inv r ∧ inv r = t ∧
      (∀ᶠ a in 𝓝 r, d (inv a) = a ∧
        p (inv a) = OrbitSurface.projection Γ ((chart k).symm (σ * a, g a))) ∧ P g

theorem LocalFermiCuffGraph.withUnconstrainedAngle
    {k : K} {p : ℝ → OrbitSurface Γ} {t : ℝ}
    (h : LocalFermiCuffGraph Δ F hs hd z hz k p t) :
    LocalFermiCuffGraphWithAngle Δ F hs hd z hz (fun _ => True) k p t := by
  obtain ⟨σ, g, hσ, hg, hP, inv, hC, h0, hInv⟩ := h
  exact ⟨σ, g, inv, hσ, hg, hP, hC, h0, hInv, trivial⟩

/-- A regular old trace admits a globally smooth angular representative
for its local Fermi graph. Only the germ is used on the physical piece. -/
theorem finiteCut_fermi_graph_with_smooth_angle
    (k : K) (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hReg : ∀ᶠ s in 𝓝 t, regularOrbitCurveAt Γ p s)
    (hNear : infDist (p t) (cuff k) ∈ Ioo 0 (width k))
    (hGraph : LocalFermiCuffGraph Δ F hs hd z hz k p t) :
    LocalFermiCuffGraphWithAngle Δ F hs hd z hz (ContDiff ℝ (⊤ : ℕ∞)) k p t := by
  let d (s : ℝ) := infDist (p s) (cuff k)
  obtain ⟨σ, g, inv, hσ, hg, hProj, hInvC, hInvT, hInv⟩ :=
    finiteCut_smooth_graph_of_local_fermi_graph Δ F hs hd z hz k p t hReg hNear hGraph
  obtain ⟨G, hG, hEq⟩ := exists_global_smooth_real_germ hg
  have hpC : ContinuousAt p t := by
    obtain ⟨q, hq, hqS, _⟩ := hReg.self_of_nhds
    have hqC : ContinuousAt q t :=
      UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr hqS.continuousAt
    exact ((OrbitSurface.continuous_projection Γ).continuousAt.comp hqC).congr hq.symm
  have hd : ContinuousAt d t := (continuous_infDist_pt (s := cuff k)).continuousAt.comp hpC
  refine ⟨σ, G, inv, hσ, hG.contDiffAt, ?_, hInvC, hInvT, ?_, hG⟩
  · filter_upwards [hProj, hd.eventually hEq] with s hs he
    change p s = OrbitSurface.projection Γ ((chart k).symm (σ * d s, G (d s)))
    rw [← he]
    exact hs
  · filter_upwards [hInv, hEq] with a ha he
    refine ⟨ha.1, ?_⟩
    rw [← he]
    exact ha.2

/-- All curves in any finite family admit common regular radii tending to zero
in each genuine cuff collar. -/
theorem finiteCut_exists_regular_curve_radii (k : K) {ι : Type} [Countable ι]
    (p : ι → ℝ → OrbitSurface Γ)
    (hReg : ∀ j t, t ∈ Icc (0 : ℝ) 1 → regularOrbitCurveAt Γ (p j) t)
    (R : ℝ) (hR : 0 < R) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧
      (∀ n, 0 < τ n ∧ τ n < min R (width k)) ∧
      ∀ n j (t : unitInterval), infDist (p j t.val) (cuff k) = τ n →
        deriv (fun v => infDist (p j v) (cuff k)) t.val ≠ 0 := by
  classical
  let d (j : ι) (t : ℝ) := infDist (p j t) (cuff k)
  let bad (j : ι) := {t : ℝ | t ∈ Icc 0 1 ∧ d j t ∈ Ioo 0 (width k) ∧ deriv (d j) t = 0}
  have hBad (j : ι) : volume (d j '' bad j) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv (d j) t))
    · intro t ht
      exact (finiteCut_cuff_distance_differentiableAt Δ F hs hd z hz k (p j) t
        (hReg j t ht.1) ht.2.1).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
    · intro t ht
      simpa only [ContinuousLinearMap.det_toSpanSingleton] using ht.2.2
  let Z := ⋃ j, d j '' bad j
  have hZ : volume Z = 0 := measure_iUnion_null hBad
  have hw : 0 < width k := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr
      (div_pos (finiteCutBoundaryPeriod_pos Δ F hs hd z hz k) (by norm_num))))
  let b := min R (width k)
  have hb : 0 < b := lt_min hR hw
  have hChoose (n : ℕ) : ∃ v : ℝ, v ∈ Ioo 0 (b / ((n : ℝ) + 1)) ∧ v ∉ Z := by
    by_contra! hall
    have hz' := measure_mono_null (s := Ioo 0 (b / ((n : ℝ) + 1)))
      (show Ioo 0 (b / ((n : ℝ) + 1)) ⊆ Z from fun t ht => hall t ht) hZ
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hz'
    exact (div_pos hb (by positivity)).not_ge hz'
  choose τ hτ hAvoid using hChoose
  have hUpper (n : ℕ) : b / ((n : ℝ) + 1) ≤ b :=
    div_le_self hb.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hLim : Tendsto τ atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hτ n).1.le)
      (fun n => (hτ n).2.le)
    simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b)
  refine ⟨τ, hLim, fun n => ⟨(hτ n).1, (hτ n).2.trans_le (hUpper n)⟩, ?_⟩
  intro n j t ht hZero
  change d j t.val = τ n at ht
  apply hAvoid n
  refine mem_iUnion.mpr ⟨j, t.val, ⟨t.property, ?_, hZero⟩, ht⟩
  rw [ht]
  exact ⟨(hτ n).1, ((hτ n).2.trans_le (hUpper n)).trans_le (min_le_right _ _)⟩


/-- Common regular radii for the original proper arcs and their smooth
extensions across the endpoints. -/
theorem finiteCut_exists_regular_cuff_radii (k : K) {m : ℕ}
    (a : Fin m → C(unitInterval, X)) (ha : ∀ j, smoothProperArc Γ C (a j))
    (R : ℝ) (hR : 0 < R) :
    ∃ p : Fin m → ℝ → OrbitSurface Γ,
      (∀ (j : Fin m) (t : unitInterval), p j t.val = (a j t).val) ∧
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧
        (∀ n, 0 < τ n ∧ τ n < min R (width k)) ∧
        ∀ n (j : Fin m) (t : unitInterval),
          infDist (a j t).val (cuff k) = τ n →
          deriv (fun v => infDist (p j v) (cuff k)) t.val ≠ 0 := by
  classical
  choose p hp hReg hT0 hT1 using fun j => (ha j).2.2.2.2
  obtain ⟨τ, hLim, hSmall, hRegular⟩ :=
    finiteCut_exists_regular_curve_radii Δ F hs hd z hz k p hReg R hR
  exact ⟨p, hp, τ, hLim, hSmall, fun n j t ht => hRegular n j t ((hp j t).symm ▸ ht)⟩

/-- Regular radial contacts with a proper arc are isolated. Compactness of
the parameter interval makes the actual contact set finite. -/
theorem finiteCut_regular_cuff_contacts_finite (k : K) (a : C(unitInterval, X))
    (p : ℝ → OrbitSurface Γ)
    (hP : ∀ t : unitInterval, p t.val = (a t).val) (r : ℝ)
    (hReg : ∀ t : unitInterval, infDist (a t).val (cuff k) = r →
      deriv (fun v => infDist (p v) (cuff k)) t.val ≠ 0) :
    {t : unitInterval | infDist (a t).val (cuff k) = r}.Finite := by
  let d (t : ℝ) := infDist (p t) (cuff k)
  let L : Set unitInterval := {t | infDist (a t).val (cuff k) = r}
  have hL : IsCompact L := (isClosed_eq
    ((continuous_infDist_pt (s := cuff k)).comp (continuous_subtype_val.comp a.continuous))
    continuous_const).isCompact
  let U (t : unitInterval) : Set unitInterval :=
    {u | u.val ≠ t.val → slope d t.val u.val ≠ 0}
  have hU (t : unitInterval) (ht : t ∈ L) : U t ∈ 𝓝 t := by
    have hNZ : deriv d t.val ≠ 0 := hReg t ht
    have hD : DifferentiableAt ℝ d t.val := by
      by_contra hn
      exact hNZ (deriv_zero_of_not_differentiableAt hn)
    have hEv : ∀ᶠ u in 𝓝[≠] t.val, slope d t.val u ≠ 0 :=
      hD.hasDerivAt.tendsto_slope.eventually
        (isClosed_singleton.isOpen_compl.mem_nhds hNZ)
    have hEv' : ∀ᶠ u in 𝓝 t.val, u ≠ t.val → slope d t.val u ≠ 0 := by
      simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hEv
    exact (continuous_subtype_val.continuousAt (x := t)).eventually hEv'
  obtain ⟨S, hSub, hCover⟩ := hL.elim_nhds_subcover U hU
  refine S.finite_toSet.subset ?_
  intro u hu
  obtain ⟨t, htS, hut⟩ := mem_iUnion₂.mp (hCover hu)
  have ht : t ∈ L := hSub t htS
  have hEq : d u.val = d t.val := by
    change infDist (p u.val) (cuff k) = infDist (p t.val) (cuff k)
    rw [hP, hP]
    exact hu.trans ht.symm
  have hut' : u = t := by
    by_contra hn
    have hp : u.val ≠ t.val := fun h => hn (Subtype.ext h)
    have hNZ : slope d t.val u.val ≠ 0 := hut hp
    exact hNZ (by simp [slope, hEq])
  exact hut'.symm ▸ htS

end WP.Spectral.RelativeGeodesic
