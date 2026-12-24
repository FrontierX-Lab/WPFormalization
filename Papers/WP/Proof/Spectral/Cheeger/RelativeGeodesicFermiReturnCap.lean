import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiCylinder
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReturnJordanCap
import Papers.WP.Proof.Topology.PlanarFirstExit
import Vendor.PlanarJordan.Schoenflies.Square
import Vendor.PlanarJordan.Schoenflies.Subarc

/-! Nested actual returns on one original Fermi rail, with the original return arm and deck retained. -/


/-! An original return to a single physical Fermi rail spans strictly
less than one deck period along that rail. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private def planePairLinear : (ℝ × ℝ) →ₗ[ℝ] Plane where
  toFun p := Plane.mk p.1 p.2
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' a b := by ext i; fin_cases i <;> simp

private theorem isArcBetween_of_Icc_injOn (q : ℝ → Plane) (hq : Continuous q)
    {u v : ℝ} (huv : u < v) (hInj : InjOn q (Icc u v)) :
    IsArcBetween (q '' Icc u v) (q u) (q v) := by
  rw [← uIcc_of_le huv.le] at hInj ⊢
  exact ⟨Schoenflies.subarc q u v, (hq.comp Schoenflies.continuous_reparam).continuousOn,
    Schoenflies.injOn_subarc hInj huv.ne, Schoenflies.subarc_image,
    Schoenflies.subarc_zero, Schoenflies.subarc_one⟩

/-- The actual hyperbolic deck element shifts the physical angular
coordinate by its translation length at every radius. -/
theorem fermiPoint_deck_angular_step (g : SL(2, ℝ))
    (hg : 2 < |Matrix.trace g.val|) (r s : ℝ) :
    g • (conjugator g hg • fermiPoint r s) =
      conjugator g hg • fermiPoint r (s + translationLength g) := by
  rw [Axial.Deformation.action_via_conjugator, ← translationLength_eq_traceLength g hg,
    diagonal_smul, ← fermiPoint_shift]

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A lift of the original simple contour returning to one actual Fermi
rail before one original parameter period has an injectively projected
old arm, and its two original rail feet span less than one deck period. -/
theorem actual_original_return_fermi_rail_span
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {u v r s₁ s₂ : ℝ} (huv : u < v) (hShort : v < u + 1)
    (hStart : q u = conjugator γ hγ • fermiPoint r s₁)
    (hEnd : q v = conjugator γ hγ • fermiPoint r s₂)
    (hNoHit : ∀ t ∈ Ioo u v, (fermiFrameChart (conjugator γ hγ) (q t)).1 ≠ r) :
    |s₂ - s₁| < translationLength (γ : SL(2, ℝ)) ∧
      InjOn (OrbitSurface.projection Γ) (q '' Icc u v) := by
  let frame := conjugator γ hγ
  let e := fermiFrameChart frame
  let ell := translationLength (γ : SL(2, ℝ))
  have hEll : 0 < ell := translationLength_pos γ hγ
  obtain ⟨hInj, hProjInj, hDisjoint⟩ :=
    original_short_arc_projection_and_deck_disjointness f hf q hProj g hDeck hShort
  refine ⟨?_, hProjInj⟩
  have hu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have hv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have hEndProj : OrbitSurface.projection Γ (q u) ≠ OrbitSurface.projection Γ (q v) :=
    fun h => huv.ne (hInj hu hv h)
  have hFeet : s₁ ≠ s₂ := by
    intro h
    apply hEndProj
    rw [hStart, hEnd, h]
  obtain ⟨ε, hε, hFeetOrdered⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * s₁ < ε * s₂ := by
    obtain h | h := lt_or_gt_of_ne hFeet
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h⟩
    · exact ⟨-1, Or.inr rfl, by simp only [neg_one_mul]; linarith⟩
  let d (t : ℝ) := (e (q t)).1 - r
  have hd : Continuous d := (e.continuous.comp hq).fst.sub continuous_const
  have hNonzero (t : ℝ) (ht : t ∈ Ioo u v) : d t ≠ 0 :=
    fun h => hNoHit t ht (sub_eq_zero.mp h)
  let middle := (u + v) / 2
  have hm : middle ∈ Ioo u v := by
    constructor <;> dsimp [middle] <;> linarith
  obtain ⟨σ, hσ, hSide⟩ :
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t ∈ Ioo u v, 0 < σ * d t := by
    have hSame (t : ℝ) (ht : t ∈ Ioo u v) :=
      same_strict_sign (convex_Ioo _ _).isPreconnected d hd.continuousOn hNonzero _ _ hm ht
    rcases lt_or_gt_of_ne (hNonzero middle hm) with hn | hp
    · refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
      exact neg_one_mul (d t) ▸ neg_pos.mpr ((hSame t ht).resolve_left (fun h => hn.not_gt h.1)).2
    · refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
      simpa only [one_mul] using ((hSame t ht).resolve_right (fun h => hp.not_gt h.1)).2
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  let chart (z : ℍ) : Plane := Plane.mk (ε * (e z).2) (σ * ((e z).1 - r))
  have hChart : Continuous chart := planePairLinear.continuous_of_finiteDimensional.comp
    ((continuous_const.mul e.continuous.snd).prodMk
      (continuous_const.mul (e.continuous.fst.sub continuous_const)))
  have hChartInj : Function.Injective chart := by
    intro x y h
    apply e.injective
    have hAng : ε * (e x).2 = ε * (e y).2 := congrArg (fun p : Plane => p 0) h
    have hRad : σ * ((e x).1 - r) = σ * ((e y).1 - r) := congrArg (fun p : Plane => p 1) h
    exact Prod.ext (sub_left_injective (mul_left_cancel₀ hσ0 hRad)) (mul_left_cancel₀ hε0 hAng)
  have hChartRail (s : ℝ) : chart (frame • fermiPoint r s) = Plane.mk (ε * s) 0 := by
    change Plane.mk (ε * (fermiFrameChart frame (frame • fermiPoint r s)).2)
      (σ * ((fermiFrameChart frame (frame • fermiPoint r s)).1 - r)) = _
    rw [fermiFrameChart_apply_fermiPoint]
    simp only [sub_self, mul_zero]
  let Q := chart ∘ q
  have hQ : Continuous Q := hChart.comp hq
  have hQU : Q u = Plane.mk (ε * s₁) 0 := by
    change chart (q u) = _
    rw [hStart]
    exact hChartRail s₁
  have hQV : Q v = Plane.mk (ε * s₂) 0 := by
    change chart (q v) = _
    rw [hEnd]
    exact hChartRail s₂
  have hQI : InjOn Q (Icc u v) :=
    fun _ hs _ ht h => hInj hs ht (congrArg (OrbitSurface.projection Γ) (hChartInj h))
  have hArc : IsArcBetween (Q '' Icc u v) (Plane.mk (ε * s₁) 0) (Plane.mk (ε * s₂) 0) := by
    rw [← hQU, ← hQV]
    exact isArcBetween_of_Icc_injOn Q hQ huv hQI
  have hQSide (t : ℝ) (ht : t ∈ Ioo u v) : 0 < Q t 1 := hSide t ht
  have hStep (z : ℍ) : e (γ • z) = ((e z).1, (e z).2 + ell) := by
    have hz : frame • fermiPoint (e z).1 (e z).2 = z := fermiFrameChart_point_apply frame z
    conv_lhs => rw [← hz]
    change e ((γ : SL(2, ℝ)) • (frame • fermiPoint (e z).1 (e z).2)) = _
    rw [fermiPoint_deck_angular_step (γ : SL(2, ℝ)) hγ]
    exact fermiFrameChart_apply_fermiPoint frame _ _
  have hStepInv (z : ℍ) : e (γ⁻¹ • z) = ((e z).1, (e z).2 - ell) := by
    have h := hStep (γ⁻¹ • z)
    rw [smul_inv_smul] at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change (e z).1 = (e (γ⁻¹ • z)).1 at h₁
    change (e z).2 = (e (γ⁻¹ • z)).2 + ell at h₂
    exact Prod.ext h₁.symm (eq_sub_of_add_eq h₂.symm)
  have hγ1 : γ ≠ 1 := by
    intro he
    have h := congrArg Prod.snd (hStep (q u))
    rw [he, one_smul] at h
    change (e (q u)).2 = (e (q u)).2 + ell at h
    linarith
  obtain ⟨δ, hδ, hMove⟩ : ∃ δ : Γ, δ ≠ 1 ∧
      ∀ z, chart (δ • z) = chart z + Plane.mk ell 0 := by
    rcases hε with he | he
    · refine ⟨γ, hγ1, ?_⟩
      intro z
      change Plane.mk (ε * (e (γ • z)).2) (σ * ((e (γ • z)).1 - r)) = _
      rw [hStep]
      ext i
      fin_cases i <;> simp [chart, he]
    · refine ⟨γ⁻¹, inv_ne_one.mpr hγ1, ?_⟩
      intro z
      change Plane.mk (ε * (e (γ⁻¹ • z)).2) (σ * ((e (γ⁻¹ • z)).1 - r)) = _
      rw [hStepInv]
      ext i
      fin_cases i <;> simp [chart, he, sub_eq_add_neg, add_comm]
  have hTranslated : Disjoint (Q '' Icc u v)
      ((fun x : Plane => x + Plane.mk ell 0) '' (Q '' Icc u v)) := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨_, ⟨t', ht', rfl⟩, he⟩
    have hqEqual : δ • q t' = q t := hChartInj ((hMove (q t')).trans he)
    exact disjoint_left.mp (hDisjoint δ hδ) (mem_image_of_mem q ht) ⟨q t', mem_image_of_mem q ht', hqEqual⟩
  have hEnds : ε * s₁ + ell ≠ ε * s₂ := by
    intro he
    have hChartEq : chart (δ • q u) = chart (q v) := by
      rw [hMove]
      change Q u + Plane.mk ell 0 = Q v
      rw [hQU, hQV, ← he]
      ext i
      fin_cases i <;> simp
    have hqEq := hChartInj hChartEq
    exact hEndProj ((OrbitSurface.projection_smul Γ δ (q u)).symm.trans
      (congrArg (OrbitSurface.projection Γ) hqEq))
  have hSpan := short_rail_span_of_disjoint_translate hEll huv Q hQ hQU hQV hArc hQSide
    hTranslated hEnds
  rcases hε with h | h
  · simp only [h, one_mul] at hFeetOrdered hSpan
    rw [abs_of_pos (sub_pos.mpr hFeetOrdered)]
    linarith
  · simp only [h, neg_one_mul] at hFeetOrdered hSpan
    rw [abs_of_neg (sub_neg.mpr (by linarith))]
    linarith


end WP.Spectral.RelativeGeodesic

end


/-! Both original arms of a short actual Fermi wall return project
injectively and can meet downstairs only at the original two feet. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A short interval of an actual embedded Fermi rail is injective
under the original orbit projection. -/
theorem actual_fermiRail_projected_injOn_short_span
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {r ρ s₁ s₂ : ℝ}
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hr : |r| < ρ)
    (hSpan : |s₂ - s₁| < translationLength (γ : SL(2, ℝ))) :
    InjOn (OrbitSurface.projection Γ)
      ((fun s : ℝ => conjugator γ hγ • fermiPoint r s) '' uIcc s₁ s₂) := by
  let ell := translationLength (γ : SL(2, ℝ))
  have hEll : 0 < ell := translationLength_pos γ hγ
  let cyl := actualFermiCylinder Γ γ hγ
  have hEmbed := actualFermiCylinder_isOpenEmbedding Γ f hf lift hlift γ hEnd hγ ρ hρ
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ he
  let ps : {p : ℝ × AddCircle ell // |p.1| < ρ} := ⟨(r, (s : AddCircle ell)), hr⟩
  let pt : {p : ℝ × AddCircle ell // |p.1| < ρ} := ⟨(r, (t : AddCircle ell)), hr⟩
  have hEqual : cyl ps.val = cyl pt.val := by
    change actualFermiCylinder Γ γ hγ (r, (s : AddCircle ell)) =
      actualFermiCylinder Γ γ hγ (r, (t : AddCircle ell))
    rwa [actualFermiCylinder_apply, actualFermiCylinder_apply]
  have hAngle := congrArg (fun p => p.val.2) (hEmbed.injective hEqual : ps = pt)
  change (s : AddCircle ell) = (t : AddCircle ell) at hAngle
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hAngle)
  simp only [zsmul_eq_mul] at hn
  have hSpan' : max s₁ s₂ - min s₁ s₂ < ell := by
    obtain h | h := le_total s₁ s₂
    · rw [max_eq_right h, min_eq_left h]
      simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using hSpan
    · rw [max_eq_left h, min_eq_right h]
      simpa only [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using hSpan
  change min s₁ s₂ ≤ s ∧ s ≤ max s₁ s₂ at hs
  change min s₁ s₂ ≤ t ∧ t ≤ max s₁ s₂ at ht
  have hsL : -ell < s - t := by linarith [hs.1, ht.2]
  have hsU : s - t < ell := by linarith [hs.2, ht.1]
  have hnL : (-1 : ℝ) < (n : ℝ) := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hEll.le]
  have hnU : (n : ℝ) < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h hEll.le]
  have hnL' : (-1 : ℤ) < n := by exact_mod_cast hnL
  have hnU' : n < 1 := by exact_mod_cast hnU
  have hn0 : n = 0 := by omega
  have hst : s = t := by simpa only [hn0, Int.cast_zero, zero_mul, sub_eq_zero] using hn.symm
  rw [hst]

/-- An actual return between two consecutive projected intersections
with one Fermi rail gives two simple projected arms with precisely the
same original endpoints. -/
theorem actual_original_fermi_return_two_arms
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (f₀ : ClosedLoop (OrbitSurface Γ)) (hf₀ : f₀.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f₀.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {u v ρ r s₁ s₂ : ℝ} (huv : u < v) (hShort : v < u + 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hr : |r| < ρ)
    (hStart : q u = conjugator γ hγ • fermiPoint r s₁)
    (hEndRail : q v = conjugator γ hγ • fermiPoint r s₂)
    (hNoHit : ∀ t ∈ Ioo u v, OrbitSurface.projection Γ (q t) ∉
      range (fun s : ℝ => OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint r s))) :
    let A := q '' Icc u v
    let B := (fun s : ℝ => conjugator γ hγ • fermiPoint r s) '' uIcc s₁ s₂
    |s₂ - s₁| < translationLength (γ : SL(2, ℝ)) ∧
      InjOn (OrbitSurface.projection Γ) A ∧ InjOn (OrbitSurface.projection Γ) B ∧
      ∀ z ∈ OrbitSurface.projection Γ '' A, z ∈ OrbitSurface.projection Γ '' B →
        z = OrbitSurface.projection Γ (q u) ∨ z = OrbitSurface.projection Γ (q v) := by
  let π := OrbitSurface.projection Γ
  let frame := conjugator γ hγ
  let p (s : ℝ) : ℍ := frame • fermiPoint r s
  let A := q '' Icc u v
  let B := p '' uIcc s₁ s₂
  have hRad (t : ℝ) (ht : t ∈ Ioo u v) : (fermiFrameChart frame (q t)).1 ≠ r := by
    intro he
    have hPoint := fermiFrameChart_point_apply frame (q t)
    rw [he] at hPoint
    exact hNoHit t ht ⟨(fermiFrameChart frame (q t)).2, congrArg π hPoint⟩
  obtain ⟨hWidth, hInjA⟩ :=
    actual_original_return_fermi_rail_span f hf q hq hProj g hDeck γ hγ
      huv hShort hStart hEndRail hRad
  have hInjB : InjOn π B :=
    actual_fermiRail_projected_injOn_short_span f₀ hf₀ lift hlift γ hEnd hγ hρ hr hWidth
  refine ⟨hWidth, hInjA, hInjB, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨_, ⟨s, _, rfl⟩, h⟩
  by_cases htU : t = u
  · exact Or.inl (congrArg (π ∘ q) htU)
  by_cases htV : t = v
  · exact Or.inr (congrArg (π ∘ q) htV)
  have hIn : t ∈ Ioo u v := ⟨lt_of_le_of_ne ht.1 (fun he => htU he.symm), lt_of_le_of_ne ht.2 htV⟩
  exact False.elim (hNoHit t hIn ⟨s, h⟩)


end WP.Spectral.RelativeGeodesic

end


/-! Turn the original Fermi wall return into an actual compact disk and
one projection-injective open chart in the original finite cut. -/

noncomputable section
set_option autoImplicit false

open Metric Set Schoenflies
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem isArcBetween_image_uIcc (q : ℝ → Plane) (hq : Continuous q)
    {u v : ℝ} (huv : u ≠ v) (hInj : InjOn q (uIcc u v)) :
    IsArcBetween (q '' uIcc u v) (q u) (q v) :=
  ⟨Schoenflies.subarc q u v, (hq.comp Schoenflies.continuous_reparam).continuousOn,
    Schoenflies.injOn_subarc hInj huv, Schoenflies.subarc_image,
    Schoenflies.subarc_zero, Schoenflies.subarc_one⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- The original returned contour piece and actual Fermi rail segment
give an embedded Jordan disk with a larger open sheet in the original
cut. Every previously positioned non-null contour disjoint from the old
curve and the chosen rail avoids that same sheet. -/
theorem exists_actual_cut_fermi_return_bigon_chart {ι : Type*} [Finite ι]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, π (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (f₀ : ClosedLoop (OrbitSurface Γ)) (hf₀ : f₀.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, π (lift t) = f₀.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {u v ρ r s₁ s₂ : ℝ} (huv : u < v) (hShort : v < u + 1)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hr : |r| < ρ)
    (hStart : q u = conjugator γ hγ • fermiPoint r s₁)
    (hEndRail : q v = conjugator γ hγ • fermiPoint r s₂)
    (hOldInside : ∀ t ∈ Icc u v, π (q t) ∈ interior (imageDomain Γ C))
    (hRailInside : ∀ s, π (conjugator γ hγ • fermiPoint r s) ∈ interior (imageDomain Γ C))
    (hNoHit : ∀ t ∈ Ioo u v, π (q t) ∉
      range (fun s : ℝ => π (conjugator γ hγ • fermiPoint r s)))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (placed i) ≠ 1)
    (hAvoidOld : ∀ i, Disjoint (placed i).trace (π '' range q))
    (hAvoidRail : ∀ i, Disjoint (placed i).trace
      (range (fun s : ℝ => π (conjugator γ hγ • fermiPoint r s)))) :
    ∃ (e : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
      frontier (e '' closedBall (0 : ℂ) 1) =
        q '' Icc u v ∪ ((fun s : ℝ => conjugator γ hγ • fermiPoint r s) '' uIcc s₁ s₂) ∧
      e '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
      Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
      ∀ i, Disjoint (placed i).trace (π '' Ω) := by
  let frame := conjugator γ hγ
  let p (s : ℝ) : ℍ := frame • fermiPoint r s
  let A := q '' Icc u v
  let B := p '' uIcc s₁ s₂
  obtain ⟨_, hInjA, hInjB, hMeet⟩ := actual_original_fermi_return_two_arms
    f hf q hq hProj g hDeck f₀ hf₀ lift hlift γ hEnd hγ huv hShort hρ hr hStart hEndRail hNoHit
  have hQInj := (original_short_arc_projection_and_deck_disjointness f hf q hProj g hDeck hShort).1
  have hpCont : Continuous p := (continuous_const_smul frame).comp
    (fermiChart.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hpInj : Function.Injective p := by
    intro a b h
    change frame • fermiPoint r a = frame • fermiPoint r b at h
    have he := congrArg (fermiFrameChart frame) h
    rw [fermiFrameChart_apply_fermiPoint, fermiFrameChart_apply_fermiPoint] at he
    exact congrArg Prod.snd he
  have hs : s₁ ≠ s₂ := by
    intro he
    apply huv.ne
    refine hQInj ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ ?_
    change π (q u) = π (q v)
    rw [hStart, hEndRail, he]
  let c : ℍ ≃ₜ Plane := fermiChart.trans
    (Complex.equivRealProdCLM.toHomeomorph.symm.trans
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toHomeomorph)
  have hAA : IsArcBetween (c '' A) (c (q u)) (c (q v)) := by
    rw [show c '' A = (c ∘ q) '' Icc u v from image_image _ _ _]
    have hArcInj : InjOn (c ∘ q) (uIcc u v) := by
      rw [uIcc_of_le huv.le]
      exact fun _ ha _ hb he => hQInj ha hb (congrArg π (c.injective he))
    simpa only [uIcc_of_le huv.le, Function.comp_apply] using
      isArcBetween_image_uIcc (c ∘ q) (c.continuous.comp hq) huv.ne hArcInj
  have hBB : IsArcBetween (c '' B) (c (q u)) (c (q v)) := by
    rw [show c '' B = (c ∘ p) '' uIcc s₁ s₂ from image_image _ _ _, hStart, hEndRail]
    exact isArcBetween_image_uIcc (c ∘ p) (c.continuous.comp hpCont) hs
      (c.injective.comp hpInj).injOn
  have hLiftInterior {x : ℍ} (hx : π x ∈ interior (imageDomain Γ C)) :
      x ∈ cutComponent Δ F z := by
    have hm : x ∈ π ⁻¹' interior (imageDomain Γ C) := hx
    rw [preimage_interior Γ C (pieceDomain_invariant Δ F z),
      pieceDomain_interior_eq_component Δ F z hz] at hm
    exact hm
  have hInside : A ∪ B ⊆ cutComponent Δ F z := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨s, _, rfl⟩)
    · exact hLiftInterior (hOldInside t ht)
    · exact hLiftInterior (hRailInside s)
  have hAvoid (i : ι) : Disjoint (placed i).trace (π '' (A ∪ B)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨_, (⟨t, _, rfl⟩ | ⟨s, _, rfl⟩), rfl⟩
    · exact disjoint_left.mp (hAvoidOld i) hx (mem_image_of_mem π (mem_range_self t))
    · exact disjoint_left.mp (hAvoidRail i) hx (mem_range_self s)
  exact exists_actual_cut_bigon_chart_of_two_arcs Δ F z hz c A B (q u) (q v)
    hAA hBB hInjA hInjB hMeet hInside placed hNonNull hAvoid


end WP.Spectral.RelativeGeodesic

end


/-! A cap interior formed by a true Fermi return misses the complete
physical projected rail, including every other lift of that rail. -/

noncomputable section
set_option autoImplicit false

open Function Set Metric
open scoped MatrixGroups UpperHalfPlane Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- All true deck translates of an actual embedded Fermi rail either
coincide with that rail or miss it entirely. -/
theorem actual_fermi_rail_deck_translate_eq_or_disjoint
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {r : ℝ} (hr : |r| <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (δ : Γ) :
    let R := range (fun s : ℝ => conjugator γ hγ • fermiPoint r s)
    (fun z : ℍ => δ • z) '' R = R ∨ Disjoint ((fun z : ℍ => δ • z) '' R) R := by
  let frame := conjugator γ hγ
  let ell := translationLength (γ : SL(2, ℝ))
  let p (s : ℝ) : ℍ := frame • fermiPoint r s
  let R := range p
  by_cases hd : Disjoint ((fun z : ℍ => δ • z) '' R) R
  · exact Or.inr hd
  left
  rw [disjoint_left] at hd
  push Not at hd
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, ⟨t, he⟩⟩ := hd
  have hEll : 0 < ell := translationLength_pos γ hγ
  have hInside (s : ℝ) : infDist (p s) (range (hyperbolicAxis γ hγ)) <
      Real.arsinh (1 / Real.sinh (ell / 2)) := by
    have h := conjugated_fermi_axis_distance γ hγ ell r (s / ell)
    rw [mul_div_cancel₀ s hEll.ne'] at h
    change infDist (p s) (range (hyperbolicAxis γ hγ)) = |r| at h
    rwa [h]
  have hTranslate : (δ : SL(2, ℝ)) • p s = p t := he.symm
  obtain ⟨n, hδ⟩ := simple_lift_collar_identification_is_power Γ f hf lift hlift γ hEnd hγ
    δ (p s) (hInside s) (hTranslate.symm ▸ hInside t)
  have hγFix : γ ∈ MulAction.stabilizer Γ R := by
    apply MulAction.mem_stabilizer_iff.mpr
    change (fun z : ℍ => γ • z) '' R = R
    have hStep (s : ℝ) : γ • p s = p (s + ell) :=
      fermiPoint_deck_angular_step (γ : SL(2, ℝ)) hγ r s
    ext x
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s + ell, (hStep s).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨p (s - ell), mem_range_self (s - ell), ?_⟩
      change γ • p (s - ell) = p s
      rw [hStep, sub_add_cancel]
  have hδFix : δ ∈ MulAction.stabilizer Γ R :=
    hδ.symm ▸ (MulAction.stabilizer Γ R).zpow_mem hγFix n
  exact MulAction.mem_stabilizer_iff.mp hδFix

/-- Connected, closed and noncompact upstairs rails cannot enter the
compact cap through the old arm or through a different rail. Thus the
entire open cap avoids the original projected rail. -/
theorem actual_fermi_return_cap_disjoint_projected_rail
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {r : ℝ} (hr : |r| <
      Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (q : ℝ → ℍ) {u v : ℝ} {K B : Set ℍ} (hK : IsCompact K)
    (hFront : frontier K = q '' Icc u v ∪ B) :
    let p := fun s : ℝ => conjugator γ hγ • fermiPoint r s
    let R := range p
    q u ∈ R → q v ∈ R → B ⊆ R →
    (∀ t ∈ Ioo u v, OrbitSurface.projection Γ (q t) ∉ range (OrbitSurface.projection Γ ∘ p)) →
    (∀ x ∈ interior K, (fermiFrameChart (conjugator γ hγ) x).1 ≠ r) →
    Disjoint (OrbitSurface.projection Γ '' interior K) (range (OrbitSurface.projection Γ ∘ p)) := by
  let frame := conjugator γ hγ
  let e := fermiFrameChart frame
  let p (s : ℝ) : ℍ := frame • fermiPoint r s
  let π := OrbitSurface.projection Γ
  let R := range p
  change q u ∈ R → q v ∈ R → B ⊆ R →
    (∀ t ∈ Ioo u v, π (q t) ∉ range (π ∘ p)) →
    (∀ x ∈ interior K, (e x).1 ≠ r) →
    Disjoint (π '' interior K) (range (π ∘ p))
  intro hU hV hB hOpen hFirst
  have hp : Continuous p := (continuous_const_smul frame).comp
    (fermiChart.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hLp (s : ℝ) : e (p s) = (r, s) := fermiFrameChart_apply_fermiPoint frame r s
  have hR : R = e ⁻¹' ({r} ×ˢ (univ : Set ℝ)) := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨by rw [hLp]; rfl, mem_univ _⟩
    · intro hx
      have hr' : (e x).1 = r := hx.1
      refine ⟨(e x).2, ?_⟩
      have he := fermiFrameChart_point_apply frame x
      rwa [hr'] at he
  have hRClosed : IsClosed R := by
    rw [hR]
    exact (isClosed_singleton.prod isClosed_univ).preimage e.continuous
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨s, hs⟩
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hs
  let M := (fun z : ℍ => δ • z) '' R
  have hxM : x ∈ M := ⟨p s, mem_range_self s, hδ⟩
  obtain hEq | hDis :=
    actual_fermi_rail_deck_translate_eq_or_disjoint f hf lift hlift γ hEnd hγ hr δ
  · change M = R at hEq
    have hxr : x ∈ R := hEq ▸ hxM
    obtain ⟨t, rfl⟩ := hxr
    exact hFirst _ hx (congrArg Prod.fst (hLp t))
  have hMClosed : IsClosed M :=
    (Homeomorph.smul (δ : SL(2, ℝ))).isClosedMap _ hRClosed
  have hMContinuous : Continuous (fun z : ℍ => δ • z) :=
    continuous_const_smul (δ : SL(2, ℝ))
  have hMConn : IsPreconnected M := by
    change IsPreconnected ((fun z : ℍ => δ • z) '' range p)
    rw [← range_comp]
    exact isPreconnected_range (hMContinuous.comp hp)
  have hMNoncompact : ¬ IsCompact M := by
    let a (z : ℍ) := (e ((δ⁻¹ : Γ) • z)).2
    have ha : Continuous a := (e.continuous.comp (continuous_const_smul (δ⁻¹ : SL(2, ℝ)))).snd
    intro hMComp
    obtain ⟨b, hb⟩ := ((hMComp.image ha).isBounded).bddAbove
    have hIn : δ • p (b + 1) ∈ M := ⟨p (b + 1), mem_range_self (b + 1), rfl⟩
    have hlt := hb (mem_image_of_mem a hIn)
    change (e (δ⁻¹ • (δ • p (b + 1)))).2 ≤ b at hlt
    rw [inv_smul_smul, hLp] at hlt
    linarith
  have hAvoid : Disjoint M (frontier K) := by
    rw [hFront]
    apply disjoint_left.mpr
    rintro y hy (⟨t, ht, rfl⟩ | hBR)
    · by_cases htU : t = u
      · exact disjoint_left.mp hDis hy (htU.symm ▸ hU)
      by_cases htV : t = v
      · exact disjoint_left.mp hDis hy (htV.symm ▸ hV)
      obtain ⟨_, ⟨s, rfl⟩, he⟩ := hy
      have hh : t ∈ Ioo u v :=
        ⟨lt_of_le_of_ne ht.1 (fun h => htU h.symm), lt_of_le_of_ne ht.2 htV⟩
      exact hOpen t hh ⟨s, (OrbitSurface.projection_smul Γ δ (p s)).symm.trans (congrArg π he)⟩
    · exact disjoint_left.mp hDis hy (hB hBR)
  exact disjoint_left.mp
    (disjoint_compact_cap_of_noncompact_connected_set hK hMClosed hMConn hMNoncompact hAvoid)
    hxM (interior_subset hx)


end WP.Spectral.RelativeGeodesic

end


/-! Separate the actual original lifted strands and locate the exits
of either orientation of a hyperbolic strand from a compact disk. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)}

/-- All iterates preserve the original real parameter exactly. -/
theorem original_lift_deck_period_zpow
    (q : ℝ → ℍ) (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t) :
    ∀ (n : ℤ) (t : ℝ), q (t + (n : ℝ)) = (g ^ n) • q t := by
  have hInv (t : ℝ) : q (t - 1) = g⁻¹ • q t := by
    have h := hDeck (t - 1)
    rw [sub_add_cancel] at h
    rw [h, inv_smul_smul]
  have hPos (n : ℕ) (t : ℝ) : q (t + (n : ℝ)) = (g ^ n) • q t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, hDeck, ih, pow_succ', mul_smul]
  have hNeg (n : ℕ) (t : ℝ) : q (t - (n : ℝ)) = ((g⁻¹) ^ n) • q t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← sub_sub, hInv, ih, pow_succ', mul_smul]
  intro n t
  cases n with
  | ofNat n => simpa using hPos n t
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Int.cast_negSucc, ← sub_eq_add_neg]
    exact hNeg (n + 1) t

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- When two lifts of the same original simple contour meet, the entire
two lifted strands agree after the actual integer shift of their original
parameters. In particular a different strand cannot cross the old arm. -/
theorem original_lift_strands_translate_of_intersection
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (δ : Γ) {s t : ℝ} (hMeet : δ • q s = q t) :
    ∃ n : ℤ, t = s + (n : ℝ) ∧ δ = g ^ n ∧
      ∀ u : ℝ, δ • q u = q (u + (n : ℝ)) := by
  have hEqual : OrbitSurface.projection Γ (q s) = OrbitSurface.projection Γ (q t) :=
    (OrbitSurface.projection_smul Γ δ (q s)).symm.trans (congrArg (OrbitSurface.projection Γ) hMeet)
  obtain ⟨n, hTime⟩ :=
    exists_integer_shift_of_original_simple_projection_eq f hf q hProj g hDeck hEqual
  have hDeckEqual : δ = g ^ n := by
    apply IsCancelSMul.right_cancel _ _ (q s)
    rw [hMeet, hTime, original_lift_deck_period_zpow q g hDeck]
  exact ⟨n, hTime, hDeckEqual, fun u => by rw [hDeckEqual, original_lift_deck_period_zpow q g hDeck]⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every original hyperbolic lifted strand exits every compact set
in both directions, also after any one fixed original deck translate. -/
theorem exists_compact_exit_both_directions_of_original_hyperbolic_lift
    (q : ℝ → ℍ) (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|)
    (δ : Γ) (s : ℝ) {K : Set ℍ} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ n ≥ N, δ • q (s + (n : ℝ)) ∉ K ∧ δ • q (s - (n : ℝ)) ∉ K := by
  let frame := conjugator g hg
  let e := fermiFrameChart frame
  let ell := translationLength (g : SL(2, ℝ))
  have hEll : 0 < ell := translationLength_pos g hg
  let angle (z : ℍ) : ℝ := (e ((δ⁻¹ : Γ) • z)).2
  have hAngle : Continuous angle := (e.continuous.comp
    (continuous_const_smul (δ⁻¹ : SL(2, ℝ)))).snd
  obtain ⟨B, hB⟩ := ((hK.image hAngle).isBounded).bddAbove
  obtain ⟨L, hL⟩ := ((hK.image hAngle).isBounded).bddBelow
  let a (u : ℝ) : ℝ := (e (q u)).2
  have hAnglePull (u : ℝ) : angle (δ • q u) = a u := by
    change (e (δ⁻¹ • (δ • q u))).2 = (e (q u)).2
    rw [inv_smul_smul]
  have hStep (u : ℝ) : a (u + 1) = a u + ell := by
    have hq := fermiFrameChart_point_apply frame (q u)
    change (e (q (u + 1))).2 = (e (q u)).2 + ell
    rw [hDeck]
    conv_lhs => rw [← hq]
    change (e ((g : SL(2, ℝ)) • (frame • fermiPoint (e (q u)).1 (e (q u)).2))).2 = _
    rw [fermiPoint_deck_angular_step (g : SL(2, ℝ)) hg]
    exact congrArg Prod.snd (fermiFrameChart_apply_fermiPoint frame _ _)
  have hStepBack (u : ℝ) : a (u - 1) = a u - ell := by
    have he := hStep (u - 1)
    rw [sub_add_cancel] at he
    exact eq_sub_of_add_eq he.symm
  have hPos (n : ℕ) : a (s + (n : ℝ)) = a s + (n : ℝ) * ell := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, hStep, ih]; ring
  have hNeg (n : ℕ) : a (s - (n : ℝ)) = a s - (n : ℝ) * ell := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← sub_sub, hStepBack, ih]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((B - a s) / ell) ((a s - L) / ell))
  refine ⟨N, ?_⟩
  intro n hn
  have hnReal : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hUpper : B - a s < (n : ℝ) * ell :=
    (div_lt_iff₀ hEll).mp ((lt_of_le_of_lt (le_max_left _ _) hN).trans_le hnReal)
  have hLower : a s - L < (n : ℝ) * ell :=
    (div_lt_iff₀ hEll).mp ((lt_of_le_of_lt (le_max_right _ _) hN).trans_le hnReal)
  constructor
  · intro h
    have hb := hB (mem_image_of_mem angle h)
    rw [hAnglePull, hPos] at hb
    linarith
  · intro h
    have hb := hL (mem_image_of_mem angle h)
    rw [hAnglePull, hNeg] at hb
    linarith


end WP.Spectral.RelativeGeodesic

end


/-! In a Fermi return disk, a new portion of the original curve cannot
enter or exit through the already identified old return arm. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- The Fermi sides on the other sides of two transverse endpoints of
a common positive-side return are both negative. -/
theorem eventually_negative_beyond_transverse_positive_return
    (d : ℝ → ℝ) (hd : ContDiff ℝ 1 d) {u v : ℝ} (huv : u < v)
    (hu : d u = 0) (hv : d v = 0) (hDu : deriv d u ≠ 0) (hDv : deriv d v ≠ 0)
    (hPositive : ∀ s ∈ Ioo u v, 0 < d s) :
    (∀ᶠ s in 𝓝 u, s < u → d s < 0) ∧ (∀ᶠ s in 𝓝 v, v < s → d s < 0) := by
  obtain ⟨N, hN, hCrossN⟩ := exists_signed_crossing_germ d hd u hu hDu
  obtain ⟨M, hM, hCrossM⟩ := exists_signed_crossing_germ d hd v hv hDv
  obtain ⟨p, hp, hpN⟩ := (exists_points_left_right_in_nhds (show u - 1 < u by linarith) huv hN).2
  obtain ⟨q, hq, hqM⟩ := (exists_points_left_right_in_nhds huv (show v < v + 1 by linarith) hM).1
  constructor
  · filter_upwards [hN] with s hs hsu
    exact ((hCrossN s hs hsu p hpN hp.1).resolve_right
      (fun h => (hPositive p hp).not_gt h.2)).1
  · filter_upwards [hM] with s hs hvs
    exact ((hCrossM q hqM hq.2 s hs hvs).resolve_left
      (fun h => (hPositive q hq).not_gt h.1)).2

/-- No point of the original old arm can be approached through the
interior of the disk by following that same original lift. At an endpoint
the outside continuation has the opposite signed radial side. -/
theorem eventually_outside_cap_at_original_return_arm
    {X : Type*} [TopologicalSpace X] (q : ℝ → X) (K : Set X)
    (positive : X → Prop) (hCap : ∀ x ∈ interior K, positive x)
    {u v : ℝ} (huv : u < v) (hOld : q '' Icc u v ⊆ frontier K)
    (hLeft : ∀ᶠ s in 𝓝 u, s < u → ¬ positive (q s))
    (hRight : ∀ᶠ s in 𝓝 v, v < s → ¬ positive (q s)) :
    ∀ s ∈ Icc u v, ∀ᶠ t in 𝓝 s, q t ∉ interior K := by
  have hOther (s : ℝ) (hs : s ∈ Icc u v) : q s ∉ interior K :=
    (hOld (mem_image_of_mem q hs)).2
  intro s hs
  by_cases hU : s = u
  · subst s
    filter_upwards [hLeft, Iio_mem_nhds huv] with t ht htV hIn
    by_cases htU : t < u
    · exact ht htU (hCap _ hIn)
    · exact hOther t ⟨le_of_not_gt htU, htV.le⟩ hIn
  by_cases hV : s = v
  · subst s
    filter_upwards [hRight, Ioi_mem_nhds huv] with t ht htU hIn
    by_cases htV : v < t
    · exact ht htV (hCap _ hIn)
    · exact hOther t ⟨htU.le, le_of_not_gt htV⟩ hIn
  have hsOpen : s ∈ Ioo u v :=
    ⟨lt_of_le_of_ne hs.1 (fun h => hU h.symm), lt_of_le_of_ne hs.2 hV⟩
  filter_upwards [isOpen_Ioo.mem_nhds hsOpen] with t ht
  exact hOther t (Ioo_subset_Icc_self ht)

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A piece of any actual lift which approaches a cap frontier point
from its interior misses the entire old return arm at that point. At
any contact, the original integer parameter shift would instead place
all nearby points outside the interior. -/
theorem original_lift_exits_cap_off_old_return_arm
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (K : Set ℍ) (δ : Γ) {u v t : ℝ} {T : Set ℝ} (ht : t ∈ closure T)
    (hInterior : ∀ s ∈ T, δ • q s ∈ interior K)
    (hOldNear : ∀ s ∈ Icc u v, ∀ᶠ x in 𝓝 s, q x ∉ interior K) :
    δ • q t ∉ q '' Icc u v := by
  rintro ⟨s, hs, he⟩
  obtain ⟨n, hShift, _, hAgree⟩ :=
    original_lift_strands_translate_of_intersection f hf q hProj g hDeck δ he.symm
  have hTime : Continuous (fun x : ℝ => x + (n : ℝ)) := continuous_id.add continuous_const
  have hNear : ∀ᶠ x in 𝓝 t, q (x + (n : ℝ)) ∉ interior K := by
    have hP := hOldNear s hs
    rw [hShift] at hP
    exact hTime.continuousAt hP
  obtain ⟨x, hx, hxT⟩ := mem_closure_iff_nhds.mp ht _ hNear
  exact hx ((hAgree x) ▸ hInterior x hxT)


end WP.Spectral.RelativeGeodesic

end


/-! Local interior of an actual return cap along the interior of its
physical rail arm. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology Schoenflies
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private def planeToPair : Plane ≃ₜ ℝ × ℝ :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph

private def signedFermiRailChart (frame : SL(2, ℝ)) (r σ : ℝ) (hσ : σ ≠ 0) : ℍ ≃ₜ Plane where
  toFun z := Plane.mk (fermiFrameChart frame z).2 (σ * ((fermiFrameChart frame z).1 - r))
  invFun p := frame • fermiPoint (p 1 / σ + r) (p 0)
  left_inv z := by
    change frame • fermiPoint ((σ * ((fermiFrameChart frame z).1 - r)) / σ + r)
      (fermiFrameChart frame z).2 = z
    rw [mul_div_cancel_left₀ _ hσ, sub_add_cancel, fermiFrameChart_point_apply]
  right_inv p := by
    change Plane.mk (fermiFrameChart frame (frame • fermiPoint (p 1 / σ + r) (p 0))).2
      (σ * ((fermiFrameChart frame (frame • fermiPoint (p 1 / σ + r) (p 0))).1 - r)) = p
    rw [fermiFrameChart_apply_fermiPoint]
    ext i
    fin_cases i
    · rfl
    · change σ * (p 1 / σ + r - r) = p 1
      rw [add_sub_cancel_right, mul_comm, div_mul_cancel₀ _ hσ]
  continuous_toFun := planeToPair.symm.continuous.comp
    ((fermiFrameChart frame).continuous.snd.prodMk
      (continuous_const.mul ((fermiFrameChart frame).continuous.fst.sub continuous_const)))
  continuous_invFun := (continuous_const_smul frame).comp
    (fermiChart.symm.continuous.comp
      (((Plane.continuous_coord 1).div_const σ |>.add continuous_const).prodMk
        (Plane.continuous_coord 0)))

private theorem interior_plane_upperHalf :
    interior {x : Plane | 0 ≤ x 1} = {x : Plane | 0 < x 1} := by
  let height : Plane → ℝ := Prod.snd ∘ planeToPair
  have hCont : Continuous height := continuous_snd.comp planeToPair.continuous
  have hOpen : IsOpenMap height := isOpenMap_snd.comp planeToPair.isOpenMap
  change interior (height ⁻¹' Ici (0 : ℝ)) = height ⁻¹' Ioi (0 : ℝ)
  rw [← hOpen.preimage_interior_eq_interior_preimage hCont, interior_Ici]

private theorem plane_cap_germs
    {K A B : Set Plane} (hK : IsCompact K) (hAK : closure (interior K) = K)
    (hA : IsClosed A) (hFront : frontier K = A ∪ B)
    (hSide : ∀ x ∈ A, 0 ≤ x 1) (hRail : ∀ x ∈ B, x 1 = 0) :
    (∀ x ∈ interior K, 0 < x 1) ∧
      ∀ x ∈ B, x ∉ A → ∀ᶠ y in 𝓝 x, 0 < y 1 → y ∈ interior K := by
  have hHalf : Convex ℝ {x : Plane | 0 ≤ x 1} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y) 1
    rw [Plane.smul_add_apply]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hKHalf : K ⊆ {x : Plane | 0 ≤ x 1} := by
    refine compact_subset_convex_of_frontier_subset hK hHalf ⟨0, by simp⟩ ?_
    rw [hFront]
    rintro x (ha | hb)
    · exact hSide x ha
    · simp only [mem_setOf_eq, hRail x hb, le_refl]
  have hKPos : ∀ x ∈ interior K, 0 < x 1 := by
    intro x hx
    have he := interior_mono hKHalf hx
    rwa [interior_plane_upperHalf] at he
  refine ⟨hKPos, ?_⟩
  intro x hx hxA
  obtain ⟨ε, hε, hAvoid⟩ := Metric.mem_nhds_iff.mp (hA.isOpen_compl.mem_nhds hxA)
  let D := ball x ε ∩ {y : Plane | 0 < y 1}
  have hD : Convex ℝ D := by
    apply (convex_ball _ _).inter
    intro a ha b hb c d hc hd hSum
    change 0 < (c • a + d • b) 1
    rw [Plane.smul_add_apply]
    rcases hc.eq_or_lt with he | ht
    · have hd₁ : d = 1 := by linarith
      simpa [← he, hd₁] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos ht ha) (mul_nonneg hd (le_of_lt hb))
  have hDFront : Disjoint D (frontier K) := by
    rw [hFront]
    apply disjoint_left.mpr
    rintro y hy (hya | hyb)
    · exact hAvoid hy.1 hya
    · exact (show 0 < y 1 from hy.2).ne' (hRail y hyb)
  have hDcover : D ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases hMem : y ∈ K
    · exact Or.inl (by
        by_contra hNotInterior
        exact disjoint_left.mp hDFront hy ⟨subset_closure hMem, hNotInterior⟩)
    · exact Or.inr hMem
  have hxK : x ∈ K := by
    have hxFront : x ∈ frontier K := hFront.symm ▸ (Or.inr hx : x ∈ A ∪ B)
    exact hK.isClosed.closure_eq ▸ frontier_subset_closure hxFront
  have hxClosure : x ∈ closure (interior K) := hAK.symm ▸ hxK
  obtain ⟨y, hyBall, hyIn⟩ := mem_closure_iff_nhds.mp hxClosure _ (Metric.ball_mem_nhds x hε)
  have hDisj : Disjoint (interior K) Kᶜ :=
    disjoint_left.mpr (fun _ hI hC => hC (interior_subset hI))
  have hDIn : D ⊆ interior K := hD.isPreconnected.subset_left_of_subset_union
    isOpen_interior hK.isClosed.isOpen_compl hDisj hDcover ⟨y, ⟨hyBall, hKPos y hyIn⟩, hyIn⟩
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy hSideY
  exact hDIn ⟨hy, hSideY⟩

/-- For a charted compact return cap the interior is on the selected
actual Fermi side. Every point of the rail arm away from the old arm
has an interior neighborhood on that same side. -/
theorem actual_fermi_return_cap_interior_germs
    (frame : SL(2, ℝ)) (r σ : ℝ) (hσ : σ ≠ 0) (e : ℂ ≃ₜ ℍ)
    {A B : Set ℍ} (hA : IsClosed A)
    (hFront : frontier (e '' closedBall (0 : ℂ) 1) = A ∪ B)
    (hSideA : ∀ z ∈ A, 0 ≤ σ * ((fermiFrameChart frame z).1 - r))
    (hSideB : ∀ z ∈ B, (fermiFrameChart frame z).1 = r) :
    (∀ z ∈ interior (e '' closedBall (0 : ℂ) 1), 0 < σ * ((fermiFrameChart frame z).1 - r)) ∧
      ∀ z ∈ B, z ∉ A → ∀ᶠ w in 𝓝 z,
        0 < σ * ((fermiFrameChart frame w).1 - r) → w ∈ interior (e '' closedBall (0 : ℂ) 1) := by
  let K := e '' closedBall (0 : ℂ) 1
  let c := signedFermiRailChart frame r σ hσ
  have hK : IsCompact (c '' K) := ((isCompact_closedBall _ _).image e.continuous).image c.continuous
  have hReg : closure (interior (c '' K)) = c '' K := by
    rw [← c.image_interior, ← c.image_closure]
    change c '' closure (interior (e '' closedBall (0 : ℂ) 1)) = c '' K
    rw [← e.image_interior, ← e.image_closure, interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
  have hAB : frontier (c '' K) = c '' A ∪ c '' B := by
    rw [← c.image_frontier, hFront, image_union]
  have hRail (z : ℍ) : c z 1 = σ * ((fermiFrameChart frame z).1 - r) := rfl
  obtain ⟨hIn, hGerm⟩ := plane_cap_germs hK hReg (c.isClosedMap _ hA) hAB
    (by rintro _ ⟨z, hz, rfl⟩; exact hSideA z hz)
    (by rintro _ ⟨z, hz, rfl⟩; rw [hRail, hSideB z hz, sub_self, mul_zero])
  refine ⟨fun z hz => hIn (c z) (by rw [← c.image_interior]; exact mem_image_of_mem c hz), ?_⟩
  intro z hz hzA
  have hcz : c z ∉ c '' A := by
    rintro ⟨w, hw, he⟩
    exact hzA (c.injective he ▸ hw)
  have h := c.continuous.continuousAt (hGerm (c z) (mem_image_of_mem c hz) hcz)
  filter_upwards [h] with w hw hPos
  have hcw := hw hPos
  rw [← c.image_interior] at hcw
  obtain ⟨x, hx, he⟩ := hcw
  exact c.injective he ▸ hx


end WP.Spectral.RelativeGeodesic

end


/-! Follow the original lift from a genuine transverse extra rail
crossing to its first exit from the original return cap. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- A transverse zero and a positive-side germ supply an actual open
entering parameter interval in one of the original two directions. -/
theorem exists_original_entering_interval_of_transverse_germ
    {X : Type*} [TopologicalSpace X] (p : ℝ → X) (K : Set X)
    (d : ℝ → ℝ) (hd : ContDiff ℝ 1 d) (s : ℝ) (hs : d s = 0) (hDeriv : deriv d s ≠ 0)
    (hGerm : ∀ᶠ x in 𝓝 s, 0 < d x → p x ∈ interior K) :
    ∃ (ε h : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 < h ∧
      ∀ t ∈ Ioo 0 h, p (s + ε * t) ∈ interior K := by
  obtain ⟨N, hN, hCross⟩ := exists_signed_crossing_germ d hd s hs hDeriv
  obtain ⟨h, hh, hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem hN hGerm)
  have hRight (t : ℝ) (ht : t ∈ Ioo 0 h) : s + t ∈ ball s h := by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht.1]
    exact ht.2
  have hLeft (t : ℝ) (ht : t ∈ Ioo 0 h) : s - t ∈ ball s h := by
    rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht.1]
    exact ht.2
  let a := s - h / 2
  let b := s + h / 2
  have hHalf : h / 2 ∈ Ioo 0 h := ⟨by linarith, by linarith⟩
  have ha : a ∈ N := (hBall (hLeft _ hHalf)).1
  have hb : b ∈ N := (hBall (hRight _ hHalf)).1
  have haS : a < s := by dsimp [a]; linarith
  have hSb : s < b := by dsimp [b]; linarith
  rcases hCross a ha haS b hb hSb with hr | hl
  · refine ⟨1, h, Or.inl rfl, hh, ?_⟩
    intro t ht
    rw [one_mul]
    obtain ⟨htN, htGerm⟩ := hBall (hRight t ht)
    exact htGerm ((hCross a ha haS _ htN (lt_add_of_pos_right s ht.1)).resolve_right
      (fun he => hr.1.not_gt he.1)).2
  · refine ⟨-1, h, Or.inr rfl, hh, ?_⟩
    intro t ht
    rw [neg_one_mul, ← sub_eq_add_neg]
    obtain ⟨htN, htGerm⟩ := hBall (hLeft t ht)
    exact htGerm ((hCross _ htN (sub_lt_self s ht.1) b hb hSb).resolve_left
      (fun he => hl.2.not_gt he.2)).1

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual original curve entering through an interior foot of the
old cap's rail arm returns to the rail away from the old arm. Its new
interval has the actual original chronological order and length strictly
less than one period; its open arc remains inside the old physical cap. -/
theorem exists_nested_original_rail_return_of_entry
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|) (hgOne : g ≠ 1)
    (δ : Γ) (s : ℝ) {K B : Set ℍ}
    (hK : IsCompact K) (hKInj : InjOn (OrbitSurface.projection Γ) K)
    {u v : ℝ} (hFront : frontier K = q '' Icc u v ∪ B)
    (hFoot : δ • q s ∈ B \ (q '' Icc u v))
    (hOldNear : ∀ t ∈ Icc u v, ∀ᶠ x in 𝓝 t, q x ∉ interior K)
    (hEnter : ∃ (ε h : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 < h ∧
      ∀ t ∈ Ioo 0 h, δ • q (s + ε * t) ∈ interior K) :
    ∃ a b : ℝ, a < b ∧ b < a + 1 ∧ (s = a ∨ s = b) ∧
      δ • q a ∈ B \ (q '' Icc u v) ∧ δ • q b ∈ B \ (q '' Icc u v) ∧
      ∀ t ∈ Ioo a b, δ • q t ∈ interior K := by
  obtain ⟨ε, h, hε, hh, hEnter⟩ := hEnter
  let τ (x : ℝ) := s + ε * x
  let P (x : ℝ) := δ • q (τ x)
  have hτ : Continuous τ := continuous_const.add (continuous_const.mul continuous_id)
  have hP : Continuous P := (continuous_const_smul (δ : SL(2, ℝ))).comp (hq.comp hτ)
  have hKFront : frontier K ⊆ K := fun _ hx => hK.isClosed.closure_eq.subset (frontier_subset_closure hx)
  have hP0 : P 0 ∈ K := by
    apply hKFront
    rw [hFront]
    right
    simpa only [P, τ, mul_zero, add_zero] using hFoot.1
  obtain ⟨N, hN⟩ := exists_compact_exit_both_directions_of_original_hyperbolic_lift
    q g hDeck hg δ s hK
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) h)
  have hnN : N ≤ n := by exact_mod_cast (le_max_left (N : ℝ) h).trans hn.le
  have hnH : h < (n : ℝ) := (le_max_right (N : ℝ) h).trans_lt hn
  have hEnd : P (n : ℝ) ∉ K := by
    rcases hε with hε' | hε'
    · simpa only [P, τ, hε', one_mul] using (hN n hnN).1
    · simpa only [P, τ, hε', neg_one_mul, ← sub_eq_add_neg] using (hN n hnN).2
  have hHalf : h / 2 ∈ Ioo 0 h := ⟨by linarith, by linarith⟩
  have hPhalf : P (h / 2) ∈ interior K := hEnter _ hHalf
  obtain ⟨w, hw, hwFront, hBefore⟩ := WP.Topology.PlanarFirstExit.exists_firstExit
    isOpen_interior hP (hHalf.2.le.trans hnH.le)
    hPhalf (fun he => hEnd (interior_subset he))
  have hw0 : 0 < w := hHalf.1.trans hw.1
  have hPIn (t : ℝ) (ht : t ∈ Ioo 0 w) : P t ∈ interior K := by
    by_cases htHalf : t < h / 2
    · exact hEnter t ⟨ht.1, htHalf.trans hHalf.2⟩
    · exact hBefore t ⟨le_of_not_gt htHalf, ht.2⟩
  have hwF : P w ∈ frontier K :=
    ⟨closure_mono interior_subset hwFront.1, by simpa only [interior_interior] using hwFront.2⟩
  have hwK : P w ∈ K := hKFront hwF
  have hwClosure : w ∈ closure (Ioo (0 : ℝ) w) := by
    rw [closure_Ioo hw0.ne]
    exact ⟨hw0.le, le_rfl⟩
  have hShiftClosure : τ w ∈ closure (τ '' Ioo 0 w) :=
    mem_closure_image hτ.continuousAt hwClosure
  have hOff : P w ∉ q '' Icc u v :=
    original_lift_exits_cap_off_old_return_arm f hf q hProj g hDeck K δ
      hShiftClosure (by rintro _ ⟨x, hx, rfl⟩; exact hPIn x hx) hOldNear
  have hNewFoot : P w ∈ B \ (q '' Icc u v) := by
    rw [hFront] at hwF
    exact ⟨hwF.resolve_left hOff, hOff⟩
  have hShort : w < 1 := by
    by_contra! hw1
    have hOneK : P 1 ∈ K := by
      obtain he | hl := hw1.eq_or_lt
      · exact he.symm ▸ hwK
      · exact interior_subset (hPIn 1 ⟨zero_lt_one, hl⟩)
    have hPeriod : OrbitSurface.projection Γ (P 1) = OrbitSurface.projection Γ (P 0) := by
      change OrbitSurface.projection Γ (δ • q (s + ε * 1)) =
        OrbitSurface.projection Γ (δ • q (s + ε * 0))
      rw [OrbitSurface.projection_smul, OrbitSurface.projection_smul, mul_one, mul_zero, add_zero]
      rcases hε with hε' | hε'
      · rw [hε', hDeck, OrbitSurface.projection_smul]
      · rw [hε', ← sub_eq_add_neg]
        have he := hDeck (s - 1)
        rw [sub_add_cancel] at he
        rw [he, OrbitSurface.projection_smul]
    have hPoint := hKInj hOneK hP0 hPeriod
    have hPoint' : q (s + ε) = q s := by
      apply IsLeftCancelSMul.left_cancel δ _ _
      change δ • q (s + ε * 1) = δ • q (s + ε * 0) at hPoint
      simpa only [mul_one, mul_zero, add_zero] using hPoint
    apply hgOne
    rcases hε with he | he
    · rw [he, hDeck] at hPoint'
      exact IsCancelSMul.eq_one_of_smul hPoint'
    · have hBack := hDeck (s - 1)
      rw [sub_add_cancel] at hBack
      rw [he, ← sub_eq_add_neg] at hPoint'
      rw [← hPoint'] at hBack
      exact IsCancelSMul.eq_one_of_smul hBack.symm
  rcases hε with hε' | hε'
  · have hFoot' : δ • q (s + w) ∈ B \ (q '' Icc u v) := by
      simpa only [P, τ, hε', one_mul] using hNewFoot
    refine ⟨s, s + w, lt_add_of_pos_right _ hw0, by linarith, Or.inl rfl, hFoot, hFoot', ?_⟩
    intro t ht
    have hIn : t - s ∈ Ioo 0 w := ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
    simpa only [P, τ, hε', one_mul, add_sub_cancel] using hPIn (t - s) hIn
  · have hFoot' : δ • q (s - w) ∈ B \ (q '' Icc u v) := by
      simpa only [P, τ, hε', neg_one_mul, ← sub_eq_add_neg] using hNewFoot
    refine ⟨s - w, s, sub_lt_self _ hw0, by linarith, Or.inr rfl, hFoot', hFoot, ?_⟩
    intro t ht
    have hIn : s - t ∈ Ioo 0 w := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    simpa only [P, τ, hε', neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel] using hPIn (s - t) hIn


end WP.Spectral.RelativeGeodesic

end


/-! Finitely many original transverse rail events select a return with
no other original foot on its rail arm. Such a return has clean cap
interior for the original curve. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- Strictly nested geometric returns descend on the number of actual
rail feet in their base interval. A minimal actual candidate has no
foot in the open base interval. -/
theorem exists_return_without_extra_rail_foot
    (E : Finset ℝ) (candidate : ℝ → ℝ → Prop)
    (hFirst : ∃ a b : ℝ, a < b ∧ candidate a b)
    (hNested : ∀ {a b c : ℝ}, a < b → candidate a b → c ∈ E → c ∈ Ioo a b →
      ∃ p q : ℝ, a < p ∧ p < q ∧ q < b ∧ candidate p q ∧ (c = p ∨ c = q)) :
    ∃ a b : ℝ, a < b ∧ candidate a b ∧ Disjoint (Ioo a b) (E : Set ℝ) := by
  classical
  let count (a b : ℝ) : ℕ := (E.filter (fun x => x ∈ Ioo a b)).card
  let R (n : ℕ) : Prop := ∃ a b : ℝ, a < b ∧ candidate a b ∧ count a b = n
  obtain ⟨a, b, hab, hCand⟩ := hFirst
  have hR : ∃ n, R n := ⟨count a b, a, b, hab, hCand, rfl⟩
  obtain ⟨l, r, hlr, hCand', hCount⟩ := Nat.find_spec hR
  refine ⟨l, r, hlr, hCand', disjoint_left.mpr ?_⟩
  intro c hc hce
  obtain ⟨p, q, hp, hpq, hq, hPQ, hpOrq⟩ := hNested hlr hCand' hce hc
  have hLT : count p q < count l r := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro x hx
      obtain ⟨hxE, hxI⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxE, hp.trans hxI.1, hxI.2.trans hq⟩
    · intro he
      have hcOld : c ∈ E.filter (fun x => x ∈ Ioo l r) := Finset.mem_filter.mpr ⟨hce, hc⟩
      have hcNew : c ∈ Ioo p q := (Finset.mem_filter.mp (he.symm ▸ hcOld)).2
      obtain h | h := hpOrq
      · exact (lt_irrefl p) (h ▸ hcNew.1)
      · exact (lt_irrefl q) (h ▸ hcNew.2)
  have hLe : Nat.find hR ≤ count p q := Nat.find_min' hR ⟨p, q, hpq, hPQ, rfl⟩
  exact hLe.not_gt (hCount ▸ hLT)

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The original projected periodic lift has precisely the literal trace
of its original closed loop. -/
theorem original_lift_projected_trace_eq
    (f : ClosedLoop (OrbitSurface Γ)) (q : ℝ → ℍ)
    (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t) :
    range (OrbitSurface.projection Γ ∘ q) = f.trace := by
  let p := OrbitSurface.projection Γ ∘ q
  have hPer : Function.Periodic p 1 := by
    intro x
    change OrbitSurface.projection Γ (q (x + 1)) = OrbitSurface.projection Γ (q x)
    rw [hDeck, OrbitSurface.projection_smul]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    let n : ℤ := ⌊t⌋
    let w : ℝ := t - (n : ℝ)
    have hw₀ : 0 ≤ w := sub_nonneg.mpr (Int.floor_le t)
    have hw₁ : w < 1 := sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one t)
    let u : unitInterval := ⟨w, ⟨hw₀, hw₁.le⟩⟩
    refine ⟨u, ?_⟩
    rw [← hProj u]
    change p (t - (n : ℝ)) = p t
    simpa only [mul_one] using hPer.sub_int_mul_eq (x := t) n
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, hProj u⟩

/-- If the rail arm of a true compact return cap has no extra original
foot, no point of the open cap belongs to the original projected curve.
Otherwise an actual lifted strand through that point would exit through
an extra rail foot. -/
theorem original_return_cap_interior_clean_of_no_extra_rail_foot
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|)
    {K B : Set ℍ} (hK : IsCompact K) {u v : ℝ}
    (hFront : frontier K = q '' Icc u v ∪ B)
    (hOldNear : ∀ s ∈ Icc u v, ∀ᶠ x in 𝓝 s, q x ∉ interior K)
    (hNoFoot : ∀ y ∈ B \ (q '' Icc u v), OrbitSurface.projection Γ y ∉ f.trace) :
    Disjoint (OrbitSurface.projection Γ '' interior K) f.trace := by
  apply disjoint_left.mpr
  rintro _ ⟨y, hy, rfl⟩ ⟨s, hs⟩
  have hProjEq : OrbitSurface.projection Γ (q s.val) = OrbitSurface.projection Γ y :=
    (hProj s).trans hs
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hProjEq
  let p (t : ℝ) : ℍ := δ • q t
  have hp : Continuous p := (continuous_const_smul (δ : SL(2, ℝ))).comp hq
  have hsIn : p s.val ∈ interior K := by
    change δ • q s.val ∈ interior K
    rwa [hδ]
  obtain ⟨N, hN⟩ := exists_compact_exit_both_directions_of_original_hyperbolic_lift
    q g hDeck hg δ s.val hK
  have hExit : p (s.val + (N : ℝ)) ∉ interior K :=
    fun h => (hN N le_rfl).1 (interior_subset h)
  obtain ⟨r, hr, hrFront, hBefore⟩ := WP.Topology.PlanarFirstExit.exists_firstExit
    isOpen_interior hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) hsIn hExit
  have hrClosure : r ∈ closure (Ico s.val r) := by
    rw [closure_Ico hr.1.ne]
    exact ⟨hr.1.le, le_rfl⟩
  have hOff : p r ∉ q '' Icc u v :=
    original_lift_exits_cap_off_old_return_arm f hf q hProj g hDeck K δ
      hrClosure hBefore hOldNear
  have hrF : p r ∈ frontier K :=
    ⟨closure_mono interior_subset hrFront.1, by simpa only [interior_interior] using hrFront.2⟩
  rw [hFront] at hrF
  have hNew : p r ∈ B \ (q '' Icc u v) := ⟨hrF.resolve_left hOff, hOff⟩
  have hTrace : OrbitSurface.projection Γ (q r) ∈ f.trace := by
    rw [← original_lift_projected_trace_eq f q hProj g hDeck]
    exact mem_range_self r
  apply hNoFoot _ hNew
  change OrbitSurface.projection Γ (δ • q r) ∈ f.trace
  rwa [OrbitSurface.projection_smul]


end WP.Spectral.RelativeGeodesic

end


/-! A genuine extra projected Fermi crossing in an original charted
return cap yields a strictly smaller returned segment of the original
lift with the same physical rail. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The old arm cannot be approached in the cap by another portion
of the original curve. Each extra original rail crossing supplies a
strictly smaller returned segment in the unchanged parameters. -/
theorem actual_fermi_return_cap_old_arm_and_nested_returns
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : Continuous q)
    (hProj : ∀ t : unitInterval, OrbitSurface.projection Γ (q t.val) = f.map t)
    (g : Γ) (hDeck : ∀ t, q (t + 1) = g • q t)
    (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|) (hgOne : g ≠ 1)
    (f₀ : ClosedLoop (OrbitSurface Γ)) (hf₀ : f₀.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f₀.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {r u v a b : ℝ} (huv : u < v)
    (hr : |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (e : ℂ ≃ₜ ℍ)
    (hKInj : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1)) :
    let frame := conjugator γ hγ
    let π := OrbitSurface.projection Γ
    let p := fun s : ℝ => frame • fermiPoint r s
    let radius := fun (δ : Γ) (t : ℝ) => (fermiFrameChart frame (δ • q t)).1
    let K := e '' closedBall (0 : ℂ) 1
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t = r → deriv (radius δ) t ≠ 0) →
    (frontier K = q '' Icc u v ∪ p '' Icc a b) →
    ((q u = p a ∧ q v = p b) ∨ (q u = p b ∧ q v = p a)) →
    (∀ t ∈ Ioo u v, π (q t) ∉ range (π ∘ p)) →
    (∀ t ∈ Icc u v, ∀ᶠ s in 𝓝 t, q s ∉ interior K) ∧
    ∀ c ∈ Ioo a b, π (p c) ∈ f.trace →
      ∃ (δ : Γ) (w z s₁ s₂ : ℝ),
        w < z ∧ z < w + 1 ∧ s₁ ∈ Ioo a b ∧ s₂ ∈ Ioo a b ∧ s₁ ≠ s₂ ∧
        (s₁ = c ∨ s₂ = c) ∧ δ • q w = p s₁ ∧ δ • q z = p s₂ ∧
        ∀ t ∈ Ioo w z, π (δ • q t) ∉ range (π ∘ p) := by
  let frame := conjugator γ hγ
  let π := OrbitSurface.projection Γ
  let p (s : ℝ) := frame • fermiPoint r s
  let R (δ : Γ) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
  let K := e '' closedBall (0 : ℂ) 1
  let A := q '' Icc u v
  let B := p '' Icc a b
  change (∀ δ, ContDiff ℝ 1 (R δ)) →
    (∀ δ t, R δ t = r → deriv (R δ) t ≠ 0) →
    frontier K = A ∪ B →
    ((q u = p a ∧ q v = p b) ∨ (q u = p b ∧ q v = p a)) →
    (∀ t ∈ Ioo u v, π (q t) ∉ range (π ∘ p)) →
    _
  intro hSmooth hTransverse hFront hFeet hOpen
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  have hA : IsClosed A := (isCompact_Icc.image hq).isClosed
  have hCoord (s : ℝ) : fermiFrameChart frame (p s) = (r, s) :=
    fermiFrameChart_apply_fermiPoint frame r s
  have hpInj : Function.Injective p := by
    intro x y h
    have h' := congrArg (fermiFrameChart frame) h
    rw [hCoord, hCoord] at h'
    exact congrArg Prod.snd h'
  have hU : q u ∈ range p := by
    rcases hFeet with h | h
    · exact ⟨a, h.1.symm⟩
    · exact ⟨b, h.1.symm⟩
  have hV : q v ∈ range p := by
    rcases hFeet with h | h
    · exact ⟨b, h.2.symm⟩
    · exact ⟨a, h.2.symm⟩
  have hEndsA : p a ∈ A ∧ p b ∈ A := by
    have hu : q u ∈ A := ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hv : q v ∈ A := ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩
    rcases hFeet with h | h
    · exact ⟨h.1 ▸ hu, h.2 ▸ hv⟩
    · exact ⟨h.2 ▸ hv, h.1 ▸ hu⟩
  have hRzero (s : ℝ) (hs : q s ∈ range p) : R 1 s = r := by
    obtain ⟨x, hx⟩ := hs
    change (fermiFrameChart frame ((1 : Γ) • q s)).1 = r
    rw [one_smul, ← hx, hCoord]
  have hRNoZero (s : ℝ) (hs : s ∈ Ioo u v) : R 1 s - r ≠ 0 := by
    intro he
    apply hOpen s hs
    have hsR := sub_eq_zero.mp he
    change (fermiFrameChart frame ((1 : Γ) • q s)).1 = r at hsR
    rw [one_smul] at hsR
    have hp := fermiFrameChart_point_apply frame (q s)
    rw [hsR] at hp
    exact ⟨(fermiFrameChart frame (q s)).2, congrArg π hp⟩
  let d₀ (s : ℝ) := R 1 s - r
  have hd₀ : Continuous d₀ := ((hSmooth 1).sub contDiff_const).continuous
  let m := (u + v) / 2
  have hm : m ∈ Ioo u v := by constructor <;> dsimp [m] <;> linarith
  obtain ⟨σ, hσ, hPositive⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ s ∈ Ioo u v, 0 < σ * d₀ s := by
    have hSame (s : ℝ) (hs : s ∈ Ioo u v) :=
      same_strict_sign (convex_Ioo _ _).isPreconnected d₀ hd₀.continuousOn hRNoZero m s hm hs
    rcases lt_or_gt_of_ne (hRNoZero m hm) with hmNeg | hmPos
    · refine ⟨-1, by norm_num, fun s hs => ?_⟩
      simpa only [neg_one_mul, neg_pos] using ((hSame s hs).resolve_left (fun h => hmNeg.not_gt h.1)).2
    · refine ⟨1, one_ne_zero, fun s hs => ?_⟩
      simpa only [one_mul] using ((hSame s hs).resolve_right (fun h => hmPos.not_gt h.1)).2
  let d (δ : Γ) (t : ℝ) := σ * (R δ t - r)
  have hd (δ : Γ) : ContDiff ℝ 1 (d δ) := contDiff_const.mul ((hSmooth δ).sub contDiff_const)
  have hD (δ : Γ) (t : ℝ) (ht : R δ t = r) : deriv (d δ) t ≠ 0 := by
    have hRDeriv : HasDerivAt (R δ) (deriv (R δ) t) t :=
      ((hSmooth δ).differentiable (by simp)).differentiableAt.hasDerivAt
    have hDeriv := (hRDeriv.sub_const r).const_mul σ
    have he : deriv (d δ) t = σ * deriv (R δ) t := hDeriv.deriv
    rw [he]
    exact mul_ne_zero hσ (hTransverse δ t ht)
  have hDZero (δ : Γ) (t : ℝ) (ht : R δ t = r) : d δ t = 0 := by simp only [d, ht, sub_self, mul_zero]
  obtain ⟨hPast, hFuture⟩ := eventually_negative_beyond_transverse_positive_return
    (d 1) (hd 1) huv (hDZero 1 u (hRzero u hU)) (hDZero 1 v (hRzero v hV))
    (hD 1 u (hRzero u hU)) (hD 1 v (hRzero v hV)) hPositive
  let positive (x : ℍ) : Prop := 0 < σ * ((fermiFrameChart frame x).1 - r)
  have hSideA : ∀ x ∈ A, 0 ≤ σ * ((fermiFrameChart frame x).1 - r) := by
    rintro _ ⟨t, ht, rfl⟩
    have hT : 0 ≤ d 1 t := by
      by_cases htU : t = u
      · rw [htU, hDZero 1 u (hRzero u hU)]
      by_cases htV : t = v
      · rw [htV, hDZero 1 v (hRzero v hV)]
      exact (hPositive t ⟨lt_of_le_of_ne ht.1 (fun h => htU h.symm), lt_of_le_of_ne ht.2 htV⟩).le
    simpa only [d, R, one_smul] using hT
  have hSideB : ∀ x ∈ B, (fermiFrameChart frame x).1 = r := by
    rintro _ ⟨s, _, rfl⟩
    exact congrArg Prod.fst (hCoord s)
  obtain ⟨hCapPos, hGerm⟩ := actual_fermi_return_cap_interior_germs frame r σ hσ e hA hFront hSideA hSideB
  have hOldNear : ∀ t ∈ Icc u v, ∀ᶠ s in 𝓝 t, q s ∉ interior K := by
    apply eventually_outside_cap_at_original_return_arm q K positive hCapPos huv
      (fun _ h => hFront.symm ▸ (Or.inl h : _ ∈ A ∪ B))
    · filter_upwards [hPast] with t ht htu
      intro hPos
      exact (ht htu).not_gt (by simpa only [positive, d, R, one_smul] using hPos)
    · filter_upwards [hFuture] with t ht hvt
      intro hPos
      exact (ht hvt).not_gt (by simpa only [positive, d, R, one_smul] using hPos)
  refine ⟨hOldNear, ?_⟩
  intro c hC hcTrace
  have hcNotOld : p c ∉ A := by
    rintro ⟨t, ht, he⟩
    have hCNeA : p c ≠ p a := fun h => hC.1.ne' (hpInj h)
    have hCNeB : p c ≠ p b := fun h => hC.2.ne (hpInj h)
    have hCNeU : p c ≠ q u := by
      rcases hFeet with h | h
      · rwa [h.1]
      · rwa [h.1]
    have hCNeV : p c ≠ q v := by
      rcases hFeet with h | h
      · rwa [h.2]
      · rwa [h.2]
    have hT : t ∈ Ioo u v := ⟨lt_of_le_of_ne ht.1 (fun h => hCNeU (h ▸ he.symm)),
      lt_of_le_of_ne ht.2 (fun h => hCNeV (h ▸ he.symm))⟩
    exact hOpen t hT ⟨c, congrArg π he.symm⟩
  obtain ⟨t, ht⟩ := hcTrace
  have hEqπ : π (q t.val) = π (p c) := (hProj t).trans ht
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hEqπ
  have hcB : p c ∈ B := ⟨c, Ioo_subset_Icc_self hC, rfl⟩
  have hFoot : δ • q t.val ∈ B \ A := by rw [hδ]; exact ⟨hcB, hcNotOld⟩
  have hP : Continuous (fun s : ℝ => δ • q s) :=
    (continuous_const_smul (δ : SL(2, ℝ))).comp hq
  have hG : ∀ᶠ s in 𝓝 t.val, 0 < d δ s → δ • q s ∈ interior K := by
    have h := hGerm (p c) hcB hcNotOld
    rw [← hδ] at h
    exact hP.continuousAt h
  have hAt : R δ t.val = r := by
    change (fermiFrameChart frame (δ • q t.val)).1 = r
    rw [hδ, hCoord]
  obtain ⟨w, z, hwz, hShort, hWritten, hwFoot, hzFoot, hInside⟩ :=
    exists_nested_original_rail_return_of_entry f hf q hq hProj g hDeck hg hgOne δ t.val
      hK hKInj hFront hFoot hOldNear
      (exists_original_entering_interval_of_transverse_germ _ K (d δ) (hd δ) _
        (hDZero δ _ hAt) (hD δ _ hAt) hG)
  have hFootInside {x : ℍ} (hx : x ∈ B \ A) : ∃ s ∈ Ioo a b, p s = x := by
    obtain ⟨s, hs, rfl⟩ := hx.1
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, rfl⟩
    · intro he
      exact hx.2 (he ▸ hEndsA.1)
    · intro he
      exact hx.2 (he.symm ▸ hEndsA.2)
  obtain ⟨s₁, hs₁, hS₁⟩ := hFootInside hwFoot
  obtain ⟨s₂, hs₂, hS₂⟩ := hFootInside hzFoot
  have hOriginal := (original_short_arc_projection_and_deck_disjointness f hf q hProj g hDeck hShort).1
  have hsNe : s₁ ≠ s₂ := by
    intro he
    apply hwz.ne
    refine hOriginal ⟨le_rfl, hwz.le⟩ ⟨hwz.le, le_rfl⟩ ?_
    have he' : δ • q w = δ • q z := by rw [← hS₁, ← hS₂, he]
    exact congrArg π (IsLeftCancelSMul.left_cancel δ _ _ he')
  have hOriginalFoot : s₁ = c ∨ s₂ = c := by
    rcases hWritten with hw | hz
    · exact Or.inl (hpInj (hS₁.trans (hw ▸ hδ)))
    · exact Or.inr (hpInj (hS₂.trans (hz ▸ hδ)))
  have hMainCap : ∀ x ∈ interior K, (fermiFrameChart frame x).1 ≠ r := by
    intro x hx he
    exact (hCapPos x hx).ne' (by simp only [he, sub_self, mul_zero])
  have hMiss := actual_fermi_return_cap_disjoint_projected_rail f₀ hf₀ lift hlift γ hEnd hγ hr
    q hK hFront hU hV (image_subset_range _ _) hOpen hMainCap
  refine ⟨δ, w, z, s₁, s₂, hwz, hShort, hs₁, hs₂, hsNe, hOriginalFoot, hS₁.symm, hS₂.symm, ?_⟩
  intro s hs
  exact disjoint_left.mp hMiss (mem_image_of_mem π (hInside s hs))


end WP.Spectral.RelativeGeodesic

end
