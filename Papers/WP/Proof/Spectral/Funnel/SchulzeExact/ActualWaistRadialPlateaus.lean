import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndRadialDescent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualExtendedWaistEnd
import Papers.WP.Proof.Geometry.ActualCoreFunnelImages
import Papers.WP.Proof.Geometry.ActualContactWaistWordLength
import Papers.WP.Proof.Geometry.ProjectedDisplacementClosed

/-! Fixed normalized radial thresholds lie in the actual attached waist
end uniformly as the marked positive length tends to zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.CompactCoreBoundary

private theorem cosh_sub_one_eq_twice_sinh_half_sq (l : ℝ) :
    Real.cosh l - 1 = 2 * Real.sinh (l / 2) ^ 2 := by
  have h := Real.cosh_two_mul (l / 2)
  rw [show 2 * (l / 2) = l by ring] at h
  linarith only [h,Real.cosh_sq_sub_sinh_sq (l / 2)]

/-- The original signed transverse coordinate is controlled by the true
primitive displacement, and controls it up to one original waist length. -/
theorem actual_waist_scaled_transverse_displacement_bounds
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (x : ℍ) :
    translationLength A * |(coordinates A hA x).1| ≤ 2 * Real.sinh (dist x (A • x) / 2) ∧
    dist x (A • x) ≤ translationLength A + translationLength A * |(coordinates A hA x).1| := by
  let l := translationLength A
  let d := dist x (A • x)
  let v := (coordinates A hA x).1
  have hl : 0 < l := translationLength_pos A hA
  have hd : 0 ≤ d := dist_nonneg
  have hSinh : (l / 2)^2 ≤ Real.sinh (l / 2)^2 :=
    (sq_le_sq₀ (by positivity) (Real.sinh_nonneg_iff.mpr (by positivity))).mpr
      (Real.self_le_sinh_iff.mpr (by positivity))
  have hD := cosh_hyperbolic_displacement A hA x
  change Real.cosh d = Real.cosh l + (Real.cosh l - 1) * v^2 at hD
  rw [show Real.cosh d = 1 + 2 * Real.sinh (d / 2)^2 by
    linarith only [cosh_sub_one_eq_twice_sinh_half_sq d],
    show Real.cosh l = 1 + 2 * Real.sinh (l / 2)^2 by
    linarith only [cosh_sub_one_eq_twice_sinh_half_sq l]] at hD
  constructor
  · change l * |v| ≤ 2 * Real.sinh (d / 2)
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs,mul_pow]
    have hMul := mul_le_mul_of_nonneg_right hSinh (sq_nonneg v)
    nlinarith only [hD,hMul,sq_nonneg (Real.sinh (l / 2))]
  · have hU := actual_waist_displacement_le_front_length A hA x
    let u := Real.cosh (infDist x (range (hyperbolicAxis A hA)))
    have hu : 0 ≤ u := (Real.cosh_pos _).le
    have hSquare : u^2 = 1 + v^2 := by
      have h := Real.cosh_sq_sub_sinh_sq (infDist x (range (hyperbolicAxis A hA)))
      rw [infDist_hyperbolicAxis,Real.sinh_arsinh,sq_abs] at h
      dsimp only [u,v]
      rw [infDist_hyperbolicAxis]
      linarith only [h]
    have hBound : u ≤ 1 + |v| := (sq_le_sq₀ hu (by positivity)).mp (by
      rw [hSquare]
      nlinarith only [abs_nonneg v,sq_abs v])
    change d ≤ l + l * |v|
    simpa only [mul_add,mul_one] using hU.trans (mul_le_mul_of_nonneg_left hBound hl.le)

private theorem smooth_signed_waist_radial (P : SL(2, ℝ)) (k : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℂ => k * (mobiusComplex P z).re / (mobiusComplex P z).im)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  let x : ℍ := ⟨z,hz⟩
  have hA : AnalyticAt ℂ (mobiusComplex P) (x : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) x
  have h : ContDiffAt ℝ ∞ (mobiusComplex P) z := hA.contDiffAt.restrict_scalars ℝ
  have hIm : (mobiusComplex P z).im ≠ 0 := by
    change (P • UpperHalfPlane.ofComplex z).im ≠ 0
    exact (P • UpperHalfPlane.ofComplex z).im_ne_zero
  exact (((contDiffAt_const (c := k)).mul (Complex.reCLM.contDiff.contDiffAt.comp z h)).div
    (Complex.imCLM.contDiff.contDiffAt.comp z h) hIm).contDiffWithinAt

set_option maxHeartbeats 750000 in
-- The physical end proof unfolds both orbit charts and the exact displacement formula.
/-- The actual marked waist has a smooth outward radial chart with fixed
normalized thresholds, and the deep plateau retains its whole exterior. -/
theorem exists_actual_short_waist_radial_plateaus_oriented
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (hl : translationLength (γ : SL(2, ℝ)) < 1 / 16) :
    let W := wallOutside C o ho i
    let O := OrbitSurface.projection Γ '' (W ∪ displacementRegion γ (1 / 4))
    let K := (OrbitSurface.projection Γ '' closure W) ∪
      WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ γ (1 / 4)
    let D := OrbitSurface.projection Γ '' (W ∪ displacementRegion γ (Real.arsinh (1 / 256)))
    ∃ r : OrbitSurface Γ → ℝ,
      IsOpen O ∧ IsClosed K ∧ K ⊆ O ∧ D ⊆ O ∧
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ O) ∧
      (∀ q ∈ O, q ∉ K → r q ≤ -(1 / 32)) ∧ (∀ q ∈ D, -(1 / 64) ≤ r q) ∧
      ∃ k : ℝ, |k| = translationLength (γ : SL(2, ℝ)) ∧
        (∀ x ∈ W ∪ displacementRegion γ (1 / 4),
          r (OrbitSurface.projection Γ x) = k * (coordinates γ hγ x).1) ∧
        (∀ x : ℍ, x ∈ W ↔ 0 < k * (coordinates γ hγ x).1) ∧
        ∀ x ∉ W ∪ displacementRegion γ (1 / 4), k * (coordinates γ hγ x).1 ≤ -(1 / 32) := by
  dsimp only
  let W := wallOutside C o ho i
  let V := W ∪ displacementRegion γ (1 / 4)
  let l := translationLength (γ : SL(2, ℝ))
  let K := (OrbitSurface.projection Γ '' closure W) ∪
    WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ γ (1 / 4)
  let e := Real.arsinh (1 / 256)
  have he : e < 1 / 4 := by
    have h := Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1 / 4 : ℝ))
    exact Real.sinh_lt_sinh.mp (by dsimp only [e]; rw [Real.sinh_arsinh]; linarith)
  have hp : 0 < l := translationLength_pos γ hγ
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
    rw [abs_mul,abs_div,abs_abs,abs_of_pos hp,div_self (abs_ne_zero.mpr hε),mul_one]
  have hAbs (x : ℍ) : |f (x : ℂ)| = l * |(coordinates γ hγ x).1| := by
    rw [hRead,abs_mul,hKAbs]
  have hOut (x : ℍ) : x ∈ W ↔ 0 < f (x : ℂ) := by
    rw [hSign x,hRead]
    have hScale : 0 < l / |ε| := div_pos hp (abs_pos.mpr hε)
    rw [show k * (coordinates γ hγ x).1 = (l / |ε|) * (ε * (coordinates γ hγ x).1) by
      dsimp only [k]
      ring, mul_pos_iff_of_pos_left hScale]
  have hV : IsOpen V := (isOpen_wallOutside C o ho i).union (isOpen_displacementRegion γ _)
  have hf : ContDiffOn ℝ ∞ f (((↑) : ℍ → ℂ) '' V) :=
    (smooth_signed_waist_radial P k).mono (by rintro _ ⟨x,_,rfl⟩; exact x.im_pos)
  have hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      f (x : ℂ) = f (y : ℂ) := by
    intro x hx y hy hxy
    obtain ⟨n,hn⟩ := actual_extended_waist_end_fibres Γ C hInv hc hconv hgeo o ho hOne γ hγ
      hPrim i hi (1 / 4) le_rfl x hx y hy hxy
    rw [hRead,hRead,← hn,coordinates_zpow]
  have hAt (x : ℍ) (hx : x ∈ V) : r (OrbitSurface.projection Γ x) = f (x : ℂ) :=
    actualDescendedEndRadial_projection Γ V f hFibre x hx
  have hK : IsClosed K :=
    (projected_closed_wallOutside_isClosed Γ C hInv hconv o ho hc hgeo i).union
      (WP.Geometry.HyperbolicCusps.isClosed_closedDisplacementImage Γ γ _)
  refine ⟨r,(OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap V hV,hK,?_,?_,
    contDiffOn_actualDescendedEndRadial Γ V hV f hf hFibre,?_,?_,?_⟩
  · intro q hq
    rcases hq with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · have hC : closure W = W ∪ i.val := closure_wallOutside C o ho i
      rw [hC] at hx
      rcases hx with hx | hx
      · exact ⟨x,Or.inl hx,rfl⟩
      · rw [← hi] at hx
        obtain ⟨t,rfl⟩ := hx
        refine ⟨hyperbolicAxis γ hγ t,Or.inr ?_,rfl⟩
        change dist (hyperbolicAxis γ hγ t) ((γ : SL(2, ℝ)) • hyperbolicAxis γ hγ t) < _
        rw [hyperbolicAxis_translates,(isometry_hyperbolicAxis γ hγ).dist_eq,
          Real.dist_eq,show t - (t + l) = -l by ring,abs_neg,abs_of_pos hp]
        linarith
    · exact ⟨x,Or.inr ((show dist x ((γ : SL(2, ℝ)) • x) ≤ 1 / 4 from hx).trans_lt
        (by norm_num)),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    rcases hx with hx | hx
    · exact ⟨x,Or.inl hx,rfl⟩
    · have hMove : dist x ((γ : SL(2, ℝ)) • x) < 2 * e := hx
      exact ⟨x,Or.inr (hMove.trans (by linarith)),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ hNot
    rw [hAt x hx]
    have hNotW : x ∉ W := fun hW => hNot (Or.inl ⟨x,subset_closure hW,rfl⟩)
    have hNonpos : f (x : ℂ) ≤ 0 := le_of_not_gt fun h => hNotW ((hOut x).mpr h)
    by_contra! hAbove
    have hAbs' : |f (x : ℂ)| < 1 / 32 := by rwa [abs_of_nonpos hNonpos,neg_lt]
    have hUpper := (actual_waist_scaled_transverse_displacement_bounds γ hγ x).2
    rw [← hAbs x] at hUpper
    exact hNot (Or.inr ⟨x,by change dist x ((γ : SL(2, ℝ)) • x) ≤ _; linarith,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩
    rcases hx with hx | hx
    · rw [hAt x (Or.inl hx)]
      linarith [(hOut x).mp hx]
    · have hMove : dist x ((γ : SL(2, ℝ)) • x) < 2 * e := hx
      have hVx : x ∈ V := Or.inr (hMove.trans (by linarith))
      rw [hAt x hVx]
      have hLower := (actual_waist_scaled_transverse_displacement_bounds γ hγ x).1
      rw [← hAbs x] at hLower
      have hSinh : Real.sinh (dist x ((γ : SL(2, ℝ)) • x) / 2) < 1 / 256 := by
        rw [← Real.sinh_arsinh (1 / 256)]
        exact Real.sinh_lt_sinh.mpr (by linarith)
      linarith [neg_abs_le (f (x : ℂ))]
  · refine ⟨k,hKAbs,fun x hx => (hAt x hx).trans (hRead x),?_,?_⟩
    · intro x
      rw [← hRead x]
      exact hOut x
    · intro x hx
      rw [← hRead x]
      have hNonpos : f (x : ℂ) ≤ 0 := le_of_not_gt fun h => hx (Or.inl ((hOut x).mpr h))
      by_contra! hAbove
      have hAbs' : |f (x : ℂ)| < 1 / 32 := by rwa [abs_of_nonpos hNonpos,neg_lt]
      have hUpper := (actual_waist_scaled_transverse_displacement_bounds γ hγ x).2
      rw [← hAbs x] at hUpper
      apply hx
      right
      change dist x ((γ : SL(2, ℝ)) • x) < 2 * (1 / 4)
      linarith

/-- The marked waist radial cutoffs have the original fixed supports and
normalized physical profile on the entire attached end. -/
theorem exists_actual_short_waist_radial_plateaus
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (hl : translationLength (γ : SL(2, ℝ)) < 1 / 16) :
    let W := wallOutside C o ho i
    let O := OrbitSurface.projection Γ '' (W ∪ displacementRegion γ (1 / 4))
    let K := (OrbitSurface.projection Γ '' closure W) ∪
      WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ γ (1 / 4)
    let D := OrbitSurface.projection Γ '' (W ∪ displacementRegion γ (Real.arsinh (1 / 256)))
    ∃ r : OrbitSurface Γ → ℝ,
      IsOpen O ∧ IsClosed K ∧ K ⊆ O ∧ D ⊆ O ∧
      ContDiffOn ℝ ∞ (actualRadialUpperLift Γ r) (actualRadialUpstairsChart Γ O) ∧
      (∀ q ∈ O, q ∉ K → r q ≤ -(1 / 32)) ∧ (∀ q ∈ D, -(1 / 64) ≤ r q) ∧
      ∃ k : ℝ, |k| = translationLength (γ : SL(2, ℝ)) ∧
        ∀ x ∈ W ∪ displacementRegion γ (1 / 4),
          r (OrbitSurface.projection Γ x) = k * (coordinates γ hγ x).1 := by
  obtain ⟨r,hO,hK,hKO,hDO,hr,hA,hB,k,hk,hRead,_,_⟩ :=
    exists_actual_short_waist_radial_plateaus_oriented Γ C hInv hc hconv hgeo o ho hOne
      γ hγ hPrim i hi hl
  exact ⟨r,hO,hK,hKO,hDO,hr,hA,hB,k,hk,hRead⟩

end WP.V5.Spectral.SchulzeExact
