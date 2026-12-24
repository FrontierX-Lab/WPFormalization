import Papers.WP.Proof.Local.BorderedSource.ReferencePlanePunctures

/-! Affine deformations of the literal unit circle stay in the same
reference punctured plane whenever their swept annulus avoids the marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Topology.PlanarJordanBridge

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val (n+1))
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "root" => newPoint l.group (peripheralCuspClassEquiv R.val l P (Fin.last n))
local notation "T" => {p : Q // p ≠ root}
local notation "mark[" D ";" i "]" => D (labelInPlane P l i)

theorem norm_reference_circle (t : unitInterval) : ‖(circleParam (t:ℝ)).val‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using (circleParam (t:ℝ)).property

/-- Apply a specified deformation in the actual plane of the reference
surface, retaining its endpoints as a literal free homotopy. -/
theorem reference_deform_circle
    (D : T ≃ₜ ℂ) (f : ClosedLoop Old)
    (hCircle : ∀ t : unitInterval, D (oldInPlane P l (f.map t)) = (circleParam (t:ℝ)).val)
    (A : C(unitInterval × unitInterval,ℂ))
    (hAvoid : ∀ x, A x ∉ range (fun j : Fin n => mark[D;j]))
    (hZero : ∀ t : unitInterval, A (0,t) = (circleParam (t:ℝ)).val)
    (hClosed : ∀ u : unitInterval, A (u,0) = A (u,1)) :
    ∃ g : ClosedLoop Old, f.FreelyHomotopic g ∧
      ∀ t : unitInterval, D (oldInPlane P l (g.map t)) = A (1,t) := by
  let X := actual_reference_punctured_plane P l D
  let H : C(unitInterval × unitInterval,Old) :=
    ⟨fun t => X.symm ⟨A t,hAvoid t⟩,X.symm.continuous.comp (A.continuous.subtype_mk hAvoid)⟩
  have hAt (s t : unitInterval) : D (oldInPlane P l (H (s,t))) = A (s,t) :=
    congrArg Subtype.val (X.apply_symm_apply ⟨A (s,t),hAvoid (s,t)⟩)
  have hLoop (s : unitInterval) : H (s,0) = H (s,1) :=
    congrArg X.symm (Subtype.ext (hClosed s))
  let g : ClosedLoop Old := ⟨⟨fun t => H (1,t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    hLoop 1⟩
  refine ⟨g,?_,hAt 1⟩
  refine ⟨{
    toContinuousMap := H
    map_zero_left := ?_
    map_one_left := fun _ => rfl
    prop' := hLoop }⟩
  intro t
  apply X.injective
  apply Subtype.ext
  exact (hAt 0 t).trans ((hZero t).trans (hCircle t).symm)

/-- Shrink the unit circle about a point of the open disk, to any closed
radius fraction in `[0,1)`. The sole possible inside mark may be the
center, in which case the final radius is positive. -/
theorem reference_shrink_circle
    (D : T ≃ₜ ℂ) (f : ClosedLoop Old)
    (hCircle : ∀ t : unitInterval, D (oldInPlane P l (f.map t)) = (circleParam (t:ℝ)).val)
    (c : ℂ) (hc : ‖c‖ < 1) (ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hMark : ∀ j : Fin n, 1 < ‖mark[D;j]‖ ∨ (mark[D;j] = c ∧ 0 < ε)) :
    ∃ g : ClosedLoop Old, f.FreelyHomotopic g ∧
      ∀ t : unitInterval, D (oldInPlane P l (g.map t)) = c + ε • ((circleParam (t:ℝ)).val - c) := by
  let C (t : unitInterval) : ℂ := (circleParam (t:ℝ)).val
  have hC : Continuous C := continuous_subtype_val.comp
    (continuous_circleParam.comp continuous_subtype_val)
  let u (s : unitInterval) : ℝ := s.val*(1-ε)
  have hu : Continuous u := continuous_subtype_val.mul continuous_const
  let A : C(unitInterval × unitInterval,ℂ) :=
    ⟨fun p => (u p.1) • c + (1-u p.1) • C p.2,
      ((hu.comp continuous_fst).smul continuous_const).add
        ((continuous_const.sub (hu.comp continuous_fst)).smul (hC.comp continuous_snd))⟩
  have hu0 (s : unitInterval) : 0 ≤ u s := mul_nonneg s.property.1 (sub_nonneg.mpr hε₁.le)
  have hu1 (s : unitInterval) : u s ≤ 1-ε := by
    exact (mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.mpr hε₁.le)).trans_eq (one_mul _)
  have hAvoid (p : unitInterval × unitInterval) : A p ∉ range (fun i : Fin n => mark[D;i]) := by
    rintro ⟨i,hi⟩
    change mark[D;i] = A p at hi
    have hu' : 0 ≤ 1 - u p.1 := by linarith only [hu1 p.1,hε]
    rcases hMark i with hOut | ⟨hCenter,hεpos⟩
    · apply not_lt_of_ge _ hOut
      rw [hi]
      change ‖u p.1 • c + (1-u p.1) • C p.2‖ ≤ 1
      calc
        _ ≤ ‖u p.1 • c‖ + ‖(1-u p.1) • C p.2‖ := norm_add_le _ _
        _ = u p.1*‖c‖ + (1-u p.1)*1 := by
          rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hu0 _),
            abs_of_nonneg hu',show ‖C p.2‖ = 1 from norm_reference_circle p.2]
        _ ≤ 1 := by nlinarith only [mul_nonneg (hu0 p.1) (sub_nonneg.mpr hc.le)]
    · rw [hCenter] at hi
      have hCancel : (1-u p.1) • C p.2 = (1-u p.1) • c := by
        calc
          _ = A p - u p.1 • c := by change _ = (u p.1 • c + (1-u p.1) • C p.2) - _; abel
          _ = c - u p.1 • c := by rw [←hi]
          _ = _ := by rw [sub_smul,one_smul]
      have hNonzero : 1-u p.1 ≠ 0 := by linarith only [hu1 p.1,hεpos]
      have hEq := smul_right_injective ℂ hNonzero hCancel
      exact hc.ne (hEq ▸ norm_reference_circle p.2)
  have hZero (t : unitInterval) : A (0,t) = (circleParam (t:ℝ)).val := by
    change (0*(1-ε)) • c + (1-0*(1-ε)) • C t = _
    simp only [zero_mul,zero_smul,sub_zero,one_smul,zero_add,C]
  have hClosed (s : unitInterval) : A (s,0) = A (s,1) := by
    change u s • c + (1-u s) • (circleParam 0).val =
      u s • c + (1-u s) • (circleParam 1).val
    rw [circleParam_closes]
  obtain ⟨g,hg,hEnd⟩ := reference_deform_circle P l D f hCircle A hAvoid hZero hClosed
  refine ⟨g,hg,fun t => (hEnd t).trans ?_⟩
  change (1*(1-ε)) • c + (1-1*(1-ε)) • C t = c + ε • (C t-c)
  rw [one_mul,sub_sub_cancel,sub_smul,one_smul,smul_sub]
  abel

/-- When all finite labels lie inside the circle, expand it into the
actual neighborhood of the distinguished exterior puncture. -/
theorem reference_expand_circle
    (D : T ≃ₜ ℂ) (f : ClosedLoop Old)
    (hCircle : ∀ t : unitInterval, D (oldInPlane P l (f.map t)) = (circleParam (t:ℝ)).val)
    (r : ℝ) (hr : 1 ≤ r) (hInside : ∀ j : Fin n, ‖mark[D;j]‖ < 1) :
    ∃ g : ClosedLoop Old, f.FreelyHomotopic g ∧
      ∀ t : unitInterval, ‖D (oldInPlane P l (g.map t))‖ = r := by
  let C (t : unitInterval) : ℂ := (circleParam (t:ℝ)).val
  let u (s : unitInterval) : ℝ := 1+s.val*(r-1)
  let A : C(unitInterval × unitInterval,ℂ) :=
    ⟨fun p => u p.1 • C p.2,
      ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp continuous_fst).smul
        ((continuous_subtype_val.comp (continuous_circleParam.comp continuous_subtype_val)).comp continuous_snd)⟩
  have hu (s : unitInterval) : 1 ≤ u s := le_add_of_nonneg_right
    (mul_nonneg s.property.1 (sub_nonneg.mpr hr))
  have hA (s t : unitInterval) : ‖A (s,t)‖ = u s := by
    change ‖u s • C t‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (hu s)),
      show ‖C t‖ = 1 from norm_reference_circle t,mul_one]
  have hAvoid (p : unitInterval × unitInterval) : A p ∉ range (fun i : Fin n => mark[D;i]) := by
    rintro ⟨i,hi⟩
    exact (not_lt_of_ge ((hA p.1 p.2).symm ▸ hu p.1)) (hi ▸ hInside i)
  have hZero (t : unitInterval) : A (0,t) = (circleParam (t:ℝ)).val := by
    change (1+0*(r-1)) • C t = _
    simp only [zero_mul,add_zero,one_smul,C]
  have hClosed (s : unitInterval) : A (s,0) = A (s,1) := by
    change u s • (circleParam 0).val = u s • (circleParam 1).val
    rw [circleParam_closes]
  obtain ⟨g,hg,hEnd⟩ := reference_deform_circle P l D f hCircle A hAvoid hZero hClosed
  refine ⟨g,hg,fun t => ?_⟩
  rw [hEnd,hA]
  change 1+1*(r-1) = r
  linarith

#print axioms reference_deform_circle
#print axioms reference_shrink_circle
#print axioms reference_expand_circle

end WP.V5.Local.BorderedSource
