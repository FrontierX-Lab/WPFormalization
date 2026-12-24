import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualStandardWaistCuspSeparation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndRadialDescent
import Papers.WP.Proof.Geometry.ActualCoreFunnelImages

/-! At every positive waist, ordinary fixed signed-area transition
thresholds fit into the original standard collar and its full exterior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.FilledWeightCocycle

set_option maxHeartbeats 900000 in
-- The chart descends through the same actual standard collar fibres and original wall.
/-- At any positive waist the original attached standard collar supports
a signed area coordinate and plateaus of any smaller prescribed depths. -/
theorem exists_actual_standard_waist_radial_plateaus
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (R a b : ℝ) (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hb : 0 < b) (hba : b < a) (ha : a < translationLength (γ : SL(2, ℝ)) * Real.sinh R) :
    let W := wallOutside C o ho i
    let V := W ∪ {x : ℍ | infDist x i.val < R}
    let π := OrbitSurface.projection Γ
    let K := (π '' closure W) ∪ (π '' {x : ℍ | infDist x i.val ≤
      Real.arsinh (a / translationLength (γ : SL(2, ℝ)))})
    ∃ (r : OrbitSurface Γ → ℝ) (k : ℝ), |k| = translationLength (γ : SL(2, ℝ)) ∧
      IsClosed K ∧ K ⊆ π '' V ∧
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ (π '' V)) ∧
      (∀ q ∈ π '' V, q ∉ K → r q ≤ -a) ∧ (∀ q ∈ π '' W, -b ≤ r q) ∧
      (∀ x ∈ V, r (π x) = k * (coordinates γ hγ x).1) ∧
      (∀ x : ℍ, x ∈ W ↔ 0 < k * (coordinates γ hγ x).1) ∧
      ∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ -a := by
  dsimp only
  let W := wallOutside C o ho i
  let V := W ∪ {x : ℍ | infDist x i.val < R}
  let π := OrbitSurface.projection Γ
  let l := translationLength (γ : SL(2, ℝ))
  let r₀ := Real.arsinh (a / l)
  let U := {x : ℍ | infDist x i.val ≤ r₀}
  let K := (π '' closure W) ∪ (π '' U)
  have hl : 0 < l := translationLength_pos γ hγ
  have ha' := hb.trans hba
  have hR₀ : r₀ < R := by
    apply Real.sinh_lt_sinh.mp
    rw [show Real.sinh r₀ = a / l from Real.sinh_arsinh _]
    exact (div_lt_iff₀ hl).mpr (by simpa only [mul_comm] using ha)
  have hr₀ : 0 ≤ r₀ := Real.arsinh_nonneg_iff.mpr (div_nonneg ha'.le hl.le)
  obtain ⟨ε,hε,hSign⟩ := wallOutside_coordinateSign C o ho i γ hγ hi
  let k := l * (ε / |ε|)
  let P := (conjugator γ hγ)⁻¹
  let f (z : ℂ) := k * (mobiusComplex P z).re / (mobiusComplex P z).im
  let r := actualDescendedEndRadial Γ V f
  have hRead (x : ℍ) : f (x : ℂ) = k * (coordinates γ hγ x).1 := by
    have hM : mobiusComplex P (x : ℂ) = ((P • x : ℍ) : ℂ) := by
      unfold mobiusComplex
      rw [UpperHalfPlane.ofComplex_apply]
    simp only [f,hM,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    change k * (P • x).re / (P • x).im = k * ((P • x).re / (P • x).im)
    rw [mul_div_assoc]
  have hKAbs : |k| = l := by
    dsimp only [k]
    rw [abs_mul,abs_div,abs_abs,abs_of_pos hl,div_self (abs_ne_zero.mpr hε),mul_one]
  have hAbs (x : ℍ) : |f (x : ℂ)| = l * Real.sinh (infDist x i.val) := by
    rw [hRead,abs_mul,hKAbs,← hi,infDist_hyperbolicAxis,Real.sinh_arsinh]
  have hOut (x : ℍ) : x ∈ W ↔ 0 < f (x : ℂ) := by
    rw [hSign x,hRead]
    have hScale : 0 < l / |ε| := div_pos hl (abs_pos.mpr hε)
    rw [show k * (coordinates γ hγ x).1 = (l / |ε|) * (ε * (coordinates γ hγ x).1) by
      dsimp only [k]
      ring, mul_pos_iff_of_pos_left hScale]
  have hV : IsOpen V := (isOpen_wallOutside C o ho i).union
    (isOpen_lt (continuous_infDist_pt _) continuous_const)
  have hf : ContDiffOn ℝ ∞ f (((↑) : ℍ → ℂ) '' V) := by
    rintro _ ⟨x,hx,rfl⟩
    have hA : AnalyticAt ℂ (mobiusComplex P) (x : ℂ) :=
      UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) x
    have h : ContDiffAt ℝ ∞ (mobiusComplex P) (x : ℂ) := hA.contDiffAt.restrict_scalars ℝ
    have hIm : (mobiusComplex P (x : ℂ)).im ≠ 0 := (P • UpperHalfPlane.ofComplex x).im_ne_zero
    exact (((contDiffAt_const (c := k)).mul (Complex.reCLM.contDiff.contDiffAt.comp _ h)).div
      (Complex.imCLM.contDiff.contDiffAt.comp _ h) hIm).contDiffWithinAt
  have hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      f (x : ℂ) = f (y : ℂ) := by
    intro x hx y hy he
    obtain ⟨n,hn⟩ := actual_attached_standard_waist_fibres Γ C hInv hc hconv hgeo o ho hOne
      γ hγ hPrim i hi R hR x hx y hy he
    rw [hRead,hRead,← hn,coordinates_zpow]
  have hAt (x : ℍ) (hx : x ∈ V) : r (π x) = f (x : ℂ) :=
    actualDescendedEndRadial_projection Γ V f hFibre x hx
  have hCompactU : IsCompact (π '' U) := by
    dsimp only [U,π]
    rw [← hi]
    exact isCompact_actual_projected_closed_waist_metric_band Γ γ hγ r₀
  have hK : IsClosed K :=
    (projected_closed_wallOutside_isClosed Γ C hInv hconv o ho hc hgeo i).union hCompactU.isClosed
  have hFront (x : ℍ) (hx : x ∈ i.val) : x ∈ U := by
    change infDist x i.val ≤ r₀
    rw [infDist_zero_of_mem hx]
    exact hr₀
  have hThreshold (x : ℍ) (hW : x ∉ W) (hU : x ∉ U) : f (x : ℂ) ≤ -a := by
    have hNonpos : f (x : ℂ) ≤ 0 := le_of_not_gt (fun h => hW ((hOut x).mpr h))
    have hxD : r₀ < infDist x i.val := lt_of_not_ge hU
    have hxS := (Real.sinh_lt_sinh.mpr hxD).le
    rw [show Real.sinh r₀ = a / l from Real.sinh_arsinh _] at hxS
    have hxA : a ≤ l * Real.sinh (infDist x i.val) := by
      simpa only [mul_comm l] using (div_le_iff₀ hl).mp hxS
    rw [← hAbs x,abs_of_nonpos hNonpos] at hxA
    linarith
  refine ⟨r,k,hKAbs,hK,?_,contDiffOn_actualDescendedEndRadial Γ V hV f hf hFibre,
    ?_,?_,fun x hx => (hAt x hx).trans (hRead x),?_,?_⟩
  · intro q hq
    rcases hq with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · rw [closure_wallOutside C o ho i] at hx
      rcases hx with hx | hx
      · exact ⟨x,Or.inl hx,rfl⟩
      · have hxB : infDist x i.val ≤ r₀ := hFront x hx
        exact ⟨x,Or.inr (hxB.trans_lt hR₀),rfl⟩
    · have hxB : infDist x i.val ≤ r₀ := hx
      exact ⟨x,Or.inr (hxB.trans_lt hR₀),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ hNot
    rw [hAt x hx]
    exact hThreshold x (fun h => hNot (Or.inl ⟨x,subset_closure h,rfl⟩))
      (fun h => hNot (Or.inr ⟨x,h,rfl⟩))
  · rintro _ ⟨x,hx,rfl⟩
    rw [hAt x (Or.inl hx)]
    linarith [(hOut x).mp hx]
  · intro x
    rw [← hRead x]
    exact hOut x
  · intro x hx
    rw [← hRead x]
    apply hThreshold x (fun h => hx (Or.inl h))
    intro h
    have h' : infDist x i.val ≤ r₀ := h
    exact hx (Or.inr (h'.trans_lt hR₀))

end WP.V5.Spectral.SchulzeExact
