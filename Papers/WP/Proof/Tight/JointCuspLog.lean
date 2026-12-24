import Papers.WP.Proof.Tight.JointCuspCylinder
import Papers.WP.Proof.Topology.PlanarJordanBridge

/-! Normalize a single logarithm on the simply connected universal cover. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspLog
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open WP.Topology.PlanarJordanBridge
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

lemma omega_ne : (Ω) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

lemma circle (t : ℝ) : (circleParam t).val = Complex.exp (t * (Ω)) := by
  change (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  push_cast
  ring_nf

lemma unique {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f g : C(X, ℂ))
    (h : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (a : X) (ha : f a = g a) :
    f = g := by
  let F : C(X, ℂ) := ⟨Complex.exp ∘ f, Complex.continuous_exp.comp f.continuous⟩
  have hF : ∀ x, F x ∈ ({0} : Set ℂ)ᶜ := fun x => Complex.exp_ne_zero _
  exact (Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := a) (e₀ := f a) rfl hF).unique ⟨rfl, rfl⟩ ⟨ha.symm, (funext h).symm⟩

variable {Δ : SurfaceGroup} (b : ActualSimpleOriginalCurve Δ) (F : C(ℍ, ℂ))
local notation "τ" => b.val.period
local notation "γ" => b.val.axis
local notation "u₀" => (b.val.deck : PSL2)

def Round : Prop := ∀ t : I, F ((γ) (t.val * (τ))) = (circleParam t.val).val

lemma interval (h : Round b F) (f : C(ℍ, ℂ)) (he : ∀ z, Complex.exp (f z) = F z)
    (h₀ : f ((γ) 0) = 0) : ∀ t : I, f ((γ) (t.val * (τ))) = t.val * (Ω) := by
  let _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let U : C(I, ℂ) := ⟨fun t => f ((γ) (t.val * (τ))), f.continuous.comp
    (b.val.isometry.continuous.comp (continuous_subtype_val.mul continuous_const))⟩
  let V : C(I, ℂ) := ⟨fun t => t.val * (Ω),
    (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const⟩
  have hUV : U = V := unique U V (fun t =>
    (he _).trans ((h t).trans (circle t.val))) 0 (by
      change f ((γ) (0 * (τ))) = ((0 : ℝ) : ℂ) * (Ω)
      rw [zero_mul, h₀, Complex.ofReal_zero, zero_mul])
  exact fun t => DFunLike.congr_fun hUV t

lemma translate (f : C(ℍ, ℂ)) (he : ∀ z, Complex.exp (f z) = F z)
    (d : PSL2) (hd : ∀ z, F (d • z) = F z) :
    ∃ n : ℤ, ∀ z, f (d • z) = f z + n * (Ω) := by
  let _ : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let z := UpperHalfPlane.I
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    ((he (d • z)).trans ((hd z).trans (he z).symm))
  let U : C(ℍ, ℂ) := ⟨fun x => f (d • x), f.continuous.comp (isometry_smul ℍ d).continuous⟩
  let V : C(ℍ, ℂ) := ⟨fun x => f x + n * (Ω), f.continuous.add continuous_const⟩
  have hUV : U = V := unique U V (fun x =>
    ((he (d • x)).trans ((hd x).trans (he x).symm)).trans
      (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, rfl⟩).symm) z hn
  exact ⟨n, fun x => DFunLike.congr_fun hUV x⟩

lemma all_periods (H : C(ℍ, ℂ))
    (hI : ∀ t : I, H ((γ) (t.val * (τ))) = ((t.val * (τ) : ℝ) : ℂ))
    (hP : ∀ z, H ((u₀) • z) = H z + ((τ) : ℂ)) :
    ∀ s, H ((γ) s) = (s : ℂ) := by
  have h : Periodic (fun s => H ((γ) s) - (s : ℂ)) (τ) := by
    intro s
    dsimp only
    rw [← b.val.translates, hP, Complex.ofReal_add]
    ring
  intro s
  obtain ⟨r, n, hr, rfl⟩ := axis_parameter_period_reduction (τ) s b.val.period_pos
  have hh := hI ⟨r / (τ), div_nonneg hr.1 b.val.period_pos.le,
    (div_le_one b.val.period_pos).mpr hr.2.le⟩
  change H ((γ) (r / (τ) * (τ))) = ((r / (τ) * (τ) : ℝ) : ℂ) at hh
  rw [div_mul_cancel₀ _ b.val.period_pos.ne'] at hh
  have ht := h.zsmul n r
  rw [zsmul_eq_mul, hh, sub_self] at ht
  exact sub_eq_zero.mp ht

def Lift (H : C(ℍ, ℂ)) : Prop :=
  (∀ s, H ((γ) s) = (s : ℂ)) ∧ (∀ z, H ((u₀) • z) = H z + ((τ) : ℂ)) ∧
    (∀ z w, H z = H w → F z = F w) ∧
    (∀ d : PSL2, (∀ z, F (d • z) = F z) → ∃ r : ℝ, ∀ z, H (d • z) = H z + r) ∧
    ∀ (f : C(I, ℍ)) (g : C(I, ℂ)), (∀ t, Complex.exp (g t) = F (f t)) →
      g 0 = g 1 → H (f 0) = H (f 1)

set_option maxHeartbeats 920000 in
-- All closed logarithms along paths have the same vanishing increment.
theorem logarithm (h : Round b F) (hn : ∀ z, F z ≠ 0)
    (hd : ∀ z, F ((u₀) • z) = F z) : ∃ H : C(ℍ, ℂ), Lift b F H := by
  let _ : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have h₀ : Complex.exp 0 = F ((γ) 0) := by
    have hc := (h 0).trans (circle _)
    change F ((γ) (0 * (τ))) = Complex.exp (((0 : ℝ) : ℂ) * (Ω)) at hc
    simpa only [zero_mul, Complex.ofReal_zero] using hc.symm
  obtain ⟨f, ⟨hf, he⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F h₀ (fun z => hn z)
  have he' (z) : Complex.exp (f z) = F z := congrFun he z
  let v := ((τ) : ℂ) / (Ω)
  have hv : v ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr b.val.period_pos.ne') omega_ne
  have hv' : v * (Ω) = ((τ) : ℂ) := div_mul_cancel₀ _ omega_ne
  let H : C(ℍ, ℂ) := ⟨fun z => v * f z, continuous_const.mul f.continuous⟩
  have hI (t : I) : H ((γ) (t.val * (τ))) = ((t.val * (τ) : ℝ) : ℂ) := by
    change v * f _ = _
    rw [interval b F h f he' hf, mul_left_comm, hv', Complex.ofReal_mul]
  have hT (d : PSL2) (hd : ∀ z, F (d • z) = F z) :
      ∃ r : ℝ, ∀ z, H (d • z) = H z + r := by
    obtain ⟨n, h⟩ := translate F f he' d hd
    refine ⟨n * (τ), fun z => ?_⟩
    change v * f _ = v * f _ + _
    rw [h, mul_add, mul_left_comm v, hv', Complex.ofReal_mul, Complex.ofReal_intCast]
  obtain ⟨r, hr⟩ := hT (u₀) hd
  have hP : ∀ z, H ((u₀) • z) = H z + ((τ) : ℂ) := by
    have hx := hr ((γ) 0)
    have hy := hI 1
    have hz := hI 0
    change H ((γ) (1 * (τ))) = ((1 * (τ) : ℝ) : ℂ) at hy
    change H ((γ) (0 * (τ))) = ((0 * (τ) : ℝ) : ℂ) at hz
    rw [one_mul] at hy
    rw [zero_mul, Complex.ofReal_zero] at hz
    rw [b.val.translates, zero_add, hy, hz, zero_add] at hx
    rw [hx]
    exact hr
  refine ⟨H, all_periods b H hI hP, hP, ?_, hT, ?_⟩
  · intro z w hzw
    rw [← he', ← he', mul_left_cancel₀ hv (show v * f z = v * f w from hzw)]
  intro p g hg hEnds
  let _ : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨n, h₁⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((he' (p 0)).trans (hg 0).symm)
  let B : C(I, ℂ) := ⟨fun t => g t + n * (Ω), g.continuous.add continuous_const⟩
  have hB : f.comp p = B := unique (f.comp p) B (fun t =>
    ((he' (p t)).trans (hg t).symm).trans
      (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, rfl⟩).symm) 0 h₁
  have h₂ : f (p 1) = g 1 + n * (Ω) := DFunLike.congr_fun hB 1
  exact congrArg (v * ·) (h₁.trans ((congrArg (· + n * (Ω)) hEnds).trans h₂.symm))

end WP.V5.GenuineChildCut.CuspLog
end
