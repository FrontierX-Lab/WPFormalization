import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTwoArcDisk
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWaistCrosscut
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates

/-! A proper arc closed by its corresponding actual geodesic subarc
bounds a compact disk with the area charge used in Lemma M.1. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.QuotientH1
open WP.V5.Stage1.FermiCollar Schoenflies

section FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ)) (z : ℍ)
  (hz : z ∈ FiniteCut.cutOpen Δ F)

local notation "Γ" => FiniteCut.pieceGroup Δ F z
local notation "C" => FiniteCut.pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "ν" => (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))

include hz in
/-- An actual lifted proper arc and its actual waist subarc bound a
compact lift inside the piece. The canonical area of this same disk is
bounded by twice the Hausdorff length of the projected proper arc. -/
theorem finiteCut_two_arc_regularClosed_disk_lift_area_le_twice_arc
    (base : C) (axis : ℝ → ℍ) (hIso : Isometry axis) {s t : ℝ} (hst : s ≤ t)
    (p : Path (axis s) (axis t)) (q : Path (axis t) (axis s))
    (hqRange : range q = axis '' Icc s t)
    (hpc : range p ⊆ C) (hqc : range q ⊆ C)
    (hp : Function.Injective (π ∘ p)) (hq : Function.Injective (π ∘ q))
    (hcross : (π '' range p) ∩ (π '' range q) ⊆ {π (axis s), π (axis t)})
    (hfinite : ν (π '' range p) ≠ ⊤) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ C ∧ InjOn π K ∧
      π '' frontier K = (π '' range p) ∪ (π '' range q) ∧
      canonicalArea Γ C (projection Γ C base '' K) ≤ 2 * ν (π '' range p) ∧
      closure (interior K) = K := by
  obtain ⟨K, hK, hKC, hProj, hfront, hReg⟩ :=
    finiteCut_two_arc_regularClosed_disk_lift Δ F z hz p q hpc hqc hp hq hcross
  have hpInj : InjOn π (range p) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg p (hp h)
  have hqInj : InjOn π (axis '' Icc s t) := by
    rw [← hqRange]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg q (hq h)
  have hlength : ν (π '' range q) ≤ ν (π '' range p) := by
    rw [hqRange]
    exact actual_waist_subarc_hausdorff_one_le_arc Γ p.toContinuousMap hpInj axis hIso hst
      p.source p.target hqInj
  have hsum : ν (π '' frontier K) ≤ ν (π '' range p) + ν (π '' range p) :=
    (hfront ▸ measure_union_le (μ := ν) (π '' range p) (π '' range q)).trans
      (add_le_add le_rfl hlength)
  have hFK : frontier K ⊆ K := frontier_subset_closure.trans hK.isClosed.closure_eq.subset
  have hlenImage := projection_hausdorff_one_image Γ (frontier K)
    isClosed_frontier.measurableSet (hProj.mono hFK)
  have hfinF : (Measure.hausdorffMeasure 1 : Measure ℍ) (frontier K) ≠ ⊤ := by
    rw [← hlenImage]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfinite, hfinite⟩) hsum
  have hImage : (Subtype.val ∘ projection Γ C base) '' K = π '' K :=
    (show EqOn (Subtype.val ∘ projection Γ C base) π K from fun x hx =>
      projection_val_of_mem Γ C base x (hKC hx)).image_eq
  refine ⟨K, hK, hKC, hProj, hfront, ?_, hReg⟩
  rw [canonicalArea_apply Γ C (FiniteCut.pieceDomain_invariant Δ F z)
    (FiniteCut.pieceDomain_closed Δ F z), image_image]
  change OrbitSurface.area Γ ((Subtype.val ∘ projection Γ C base) '' K) ≤ _
  rw [hImage, OrbitSurface.area_image Γ hK.measurableSet hProj, two_mul]
  exact (compact_hyperbolic_region_area_le_boundary_length K hK hfinF).trans
    (hlenImage ▸ hsum)

include hz in
theorem finiteCut_two_arc_disk_lift_area_le_twice_arc
    (base : C) (axis : ℝ → ℍ) (hIso : Isometry axis) {s t : ℝ} (hst : s ≤ t)
    (p : Path (axis s) (axis t)) (q : Path (axis t) (axis s))
    (hqRange : range q = axis '' Icc s t)
    (hpc : range p ⊆ C) (hqc : range q ⊆ C)
    (hp : Function.Injective (π ∘ p)) (hq : Function.Injective (π ∘ q))
    (hcross : (π '' range p) ∩ (π '' range q) ⊆ {π (axis s), π (axis t)})
    (hfinite : ν (π '' range p) ≠ ⊤) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ C ∧ InjOn π K ∧
      π '' frontier K = (π '' range p) ∪ (π '' range q) ∧
      canonicalArea Γ C (projection Γ C base '' K) ≤ 2 * ν (π '' range p) := by
  obtain ⟨K, hK, hKC, hI, hFront, hA, _⟩ :=
    finiteCut_two_arc_regularClosed_disk_lift_area_le_twice_arc
      Δ F z hz base axis hIso hst p q hqRange hpc hqc hp hq hcross hfinite
  exact ⟨K, hK, hKC, hI, hFront, hA⟩

end FiniteCut

private theorem fermiPoint_zero_axis (t : ℝ) : fermiPoint 0 t = Axial.axis t := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [fermiPoint, Axial.axis]

/-- In a genuine Fermi frame for a cuff, the two endpoints of a simple proper
returning arc lift to a waist interval shorter than the primitive period.
The positive and negative half-collars are handled by the sign of the
normal coordinate. -/
theorem returning_arc_fermi_waist_interval_lt_period
    (Γ : Subgroup SL(2, ℝ)) (A : SL(2, ℝ)) (period : ℝ) (hPeriod : 0 < period)
    (hPeriodic : ∀ r s : ℝ,
      OrbitSurface.projection Γ (A • fermiPoint r (s + period)) =
        OrbitSurface.projection Γ (A • fermiPoint r s))
    {s t : ℝ} (p : Path (Axial.conjugateAxis A s) (Axial.conjugateAxis A t))
    (hp : Function.Injective (OrbitSurface.projection Γ ∘ p))
    (sign : ℝ) (hsign : sign ≠ 0)
    (hSide : ∀ x ∈ Ioo (0 : unitInterval) 1,
      0 < sign * (fermiCoordinates (A⁻¹ • p x)).1) :
    t - s < period := by
  let b (u : unitInterval) := fermiCoordinates (A⁻¹ • p u)
  have hBCont : Continuous b :=
    fermiChart.continuous.comp (p.continuous.const_smul _)
  have hB0 : b 0 = (0, s) := by
    change fermiCoordinates (A⁻¹ • p 0) = (0, s)
    rw [Path.source, Axial.conjugateAxis, inv_smul_smul, ← fermiPoint_zero_axis,
      fermiCoordinates_point]
  have hB1 : b 1 = (0, t) := by
    change fermiCoordinates (A⁻¹ • p 1) = (0, t)
    rw [Path.target, Axial.conjugateAxis, inv_smul_smul, ← fermiPoint_zero_axis,
      fermiCoordinates_point]
  let c : C(unitInterval, Plane) :=
    ⟨fun u => Plane.mk (b u).2 (sign * (b u).1), by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact hBCont.snd
      · exact continuous_const.mul hBCont.fst⟩
  have hBeq (u : unitInterval) : p u = A • fermiPoint (b u).1 (b u).2 := by
    simp only [b, fermiPoint_coordinates, smul_inv_smul]
  have hcInjective : Function.Injective c := by
    intro u v he
    have hl := congrArg (fun x : Plane => x 0) he
    have hr := congrArg (fun x : Plane => x 1) he
    change (b u).2 = (b v).2 at hl
    change sign * (b u).1 = sign * (b v).1 at hr
    exact hp (by
      change OrbitSurface.projection Γ (p u) = OrbitSurface.projection Γ (p v)
      rw [hBeq u, hBeq v, hl, mul_left_cancel₀ hsign hr])
  have hcDisjoint : Disjoint (range c) (range (fun u => c u + Plane.mk period 0)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, rfl⟩ ⟨v, h⟩
    have hl := congrArg (fun x : Plane => x 0) h
    have hr := congrArg (fun x : Plane => x 1) h
    change (b v).2 + period = (b u).2 at hl
    change sign * (b v).1 + 0 = sign * (b u).1 at hr
    rw [add_zero] at hr
    have hev : u = v := hp (by
      change OrbitSurface.projection Γ (p u) = OrbitSurface.projection Γ (p v)
      rw [hBeq u, hBeq v, ← hl, ← mul_left_cancel₀ hsign hr, hPeriodic])
    rw [hev] at hl
    linarith
  have h0 : c 0 1 = 0 := by change sign * (b 0).1 = 0; rw [hB0]; simp
  have h1 : c 1 1 = 0 := by change sign * (b 1).1 = 0; rw [hB1]; simp
  have h := waist_lift_displacement_lt_period c hcInjective h0 h1 hSide hPeriod hcDisjoint
  change (b 1).2 - (b 0).2 < period at h
  rwa [hB0, hB1] at h

private theorem waist_interval_injective_of_period
    {X : Type*} (f : ℝ → X) (period : ℝ) (hPeriod : 0 < period)
    (hFibers : ∀ x y, f x = f y → ∃ n : ℤ, y - x = (n : ℝ) * period)
    {s t : ℝ} (hShort : t - s < period) : InjOn f (Icc s t) := by
  intro x hx y hy he
  obtain ⟨n, hn⟩ := hFibers x y he
  have hb : |y - x| < period := abs_lt.mpr ⟨by linarith [hy.1, hx.2],
    by linarith [hy.2, hx.1]⟩
  rw [hn, abs_mul, abs_of_pos hPeriod] at hb
  have hn' : |(n : ℝ)| < 1 := by
    by_contra! h
    have hp := mul_le_mul_of_nonneg_right h hPeriod.le
    linarith
  obtain ⟨hLower, hUpper⟩ := abs_lt.mp hn'
  have hnLower : -1 < n := by exact_mod_cast hLower
  have hnUpper : n < 1 := by exact_mod_cast hUpper
  have hn0 : n = 0 := by omega
  rw [hn0] at hn
  simp at hn
  linarith

section PhysicalWaist

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ)) (z : ℍ)
  (hz : z ∈ FiniteCut.cutOpen Δ F)

local notation "Γ" => FiniteCut.pieceGroup Δ F z
local notation "C" => FiniteCut.pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "ν" => (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))

include hz in
/-- A proper returning arc on the actual piece has a charged disk once its
lift closes on one physical axis. The closing waist arc is built here and is
proved embedded from the exact periodicity and the arc's simplicity. -/
theorem finiteCut_returning_fermi_arc_disk_area_le
    (base : C) (A : SL(2, ℝ)) (period : ℝ) (hPeriod : 0 < period)
    (hPeriodic : ∀ r s : ℝ, π (A • fermiPoint r (s + period)) = π (A • fermiPoint r s))
    (hFibers : ∀ x y : ℝ, π (Axial.conjugateAxis A x) = π (Axial.conjugateAxis A y) →
      ∃ n : ℤ, y - x = (n : ℝ) * period)
    (hWaist : range (Axial.conjugateAxis A) ⊆ frontier C)
    {s t : ℝ} (hst : s < t) (p : Path (Axial.conjugateAxis A s) (Axial.conjugateAxis A t))
    (hpc : range p ⊆ C)
    (hpInt : ∀ u ∈ Ioo (0 : unitInterval) 1, p u ∈ interior C)
    (hp : Function.Injective (π ∘ p))
    (sign : ℝ) (hsign : sign ≠ 0)
    (hSide : ∀ u ∈ Ioo (0 : unitInterval) 1,
      0 < sign * (fermiCoordinates (A⁻¹ • p u)).1)
    (hfinite : ν (π '' range p) ≠ ⊤) :
    ∃ K : Set ℍ, IsCompact K ∧ K ⊆ C ∧ InjOn π K ∧
      π '' frontier K = (π '' range p) ∪ (π '' (Axial.conjugateAxis A '' Icc s t)) ∧
      canonicalArea Γ C (projection Γ C base '' K) ≤ 2 * ν (π '' range p) ∧
      closure (interior K) = K := by
  let axis := Axial.conjugateAxis A
  have hShort := returning_arc_fermi_waist_interval_lt_period Γ A period hPeriod
    hPeriodic p hp sign hsign hSide
  have hDirect : InjOn (π ∘ axis) (Icc s t) :=
    waist_interval_injective_of_period (π ∘ axis) period hPeriod hFibers hShort
  let line (r : unitInterval) := AffineMap.lineMap t s (r : ℝ)
  have hline : range line = Icc s t := by
    change range (AffineMap.lineMap t s ∘ (Subtype.val : unitInterval → ℝ)) = Icc s t
    rw [range_comp, Subtype.range_val, ← segment_eq_image_lineMap, segment_symm,
      segment_eq_Icc hst.le]
  let q : Path (axis t) (axis s) :=
    ⟨⟨axis ∘ line, (Axial.isometry_conjugateAxis A).continuous.comp
      (AffineMap.lineMap_continuous.comp continuous_subtype_val)⟩, by simp [line],
      by simp [line]⟩
  have hqRange : range q = axis '' Icc s t := by
    change range (axis ∘ line) = _
    rw [range_comp, hline]
  have hqFront : range q ⊆ frontier C := by
    rw [hqRange]
    rintro _ ⟨r, _, rfl⟩
    exact hWaist (mem_range_self r)
  have hqC : range q ⊆ C := hqFront.trans
    (frontier_subset_closure.trans (FiniteCut.pieceDomain_closed Δ F z).closure_eq.subset)
  have hqInj : Function.Injective (π ∘ q) := by
    intro u v he
    have h₁ : line u ∈ Icc s t := hline ▸ mem_range_self u
    have h₂ : line v ∈ Icc s t := hline ▸ mem_range_self v
    have hEq := hDirect h₁ h₂ he
    apply Subtype.ext
    change AffineMap.lineMap t s (u : ℝ) = AffineMap.lineMap t s (v : ℝ) at hEq
    rw [AffineMap.lineMap_apply_ring', AffineMap.lineMap_apply_ring', add_right_cancel_iff] at hEq
    exact mul_right_cancel₀ (sub_ne_zero.mpr hst.ne) hEq
  have hCross : (π '' range p) ∩ (π '' range q) ⊆ {π (axis s), π (axis t)} := by
    rintro _ ⟨⟨_, ⟨u, rfl⟩, rfl⟩, w, hw, he⟩
    by_cases hzero : u = 0
    · simp [axis, hzero, p.source]
    by_cases hone : u = 1
    · simp [axis, hone, p.target]
    have hu : u ∈ Ioo (0 : unitInterval) 1 :=
      ⟨lt_of_le_of_ne u.property.1 (fun hh => hzero hh.symm),
        lt_of_le_of_ne u.property.2 hone⟩
    have hInv := FiniteCut.pieceDomain_invariant Δ F z
    have hwin : π w ∈ frontier (imageDomain Γ C) := by
      change w ∈ π ⁻¹' frontier (imageDomain Γ C)
      rw [preimage_frontier Γ C hInv]
      exact hqFront hw
    have hin : π (p u) ∈ interior (imageDomain Γ C) := by
      change p u ∈ π ⁻¹' interior (imageDomain Γ C)
      rw [preimage_interior Γ C hInv]
      exact hpInt u hu
    exact (hwin.2 (he ▸ hin)).elim
  obtain ⟨K, hK, hKC, hI, hF, hA, hReg⟩ :=
    finiteCut_two_arc_regularClosed_disk_lift_area_le_twice_arc Δ F z hz base axis
      (Axial.isometry_conjugateAxis A) hst.le p q hqRange hpc hqC hp hqInj hCross hfinite
  exact ⟨K, hK, hKC, hI, hqRange ▸ hF, hA, hReg⟩

end PhysicalWaist

end WP.Spectral.RelativeGeodesic
