import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingElimination
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient

/-! Transverse seam cuts on the real angular lifts of the original curves. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Choose one common regular angular seam and all its deck translates.
On the compact original parameter window, each curve has finitely many
crossings. The seam avoids all designated starting angles modulo its period. -/
theorem exists_original_regular_angular_seam
    {ι : Type*} [Countable ι] (θ : ι → ℝ → ℝ) (hθ : ∀ i, ContDiff ℝ 1 (θ i))
    (avoid : ι → ℝ) {L a b u v : ℝ} (hL : 0 < L) (hab : a < b) :
    ∃ s ∈ Ioo a b,
      (∀ (i : ι) (n : ℤ) (t : ℝ), θ i t = s + (n : ℝ) * L → deriv (θ i) t ≠ 0) ∧
      (∀ (i : ι) (n : ℤ), avoid i ≠ s + (n : ℝ) * L) ∧
      ∀ i : ι, {t ∈ Icc u v | ∃ n : ℤ, θ i t = s + (n : ℝ) * L}.Finite := by
  rcases exists_common_regularHeight
    (fun j : (ι × ℤ) ⊕ (ι × ℤ) => match j with
      | .inl (i,n) => fun t => θ i t - (n : ℝ) * L
      | .inr (i,n) => fun _ => avoid i - (n : ℝ) * L)
    (by
      rintro (⟨i,n⟩ | ⟨i,n⟩)
      · exact (hθ i).differentiable one_ne_zero |>.sub (differentiable_const _)
      · exact differentiable_const _)
    hab with ⟨s,hs,hRegular⟩
  have hReg (i : ι) (n : ℤ) (t : ℝ) (ht : θ i t = s + (n : ℝ) * L) :
      deriv (θ i) t ≠ 0 := by
    have h := hRegular (.inl (i,n)) t (by dsimp; linarith)
    have hD := (((hθ i).differentiable one_ne_zero t).hasDerivAt.sub_const ((n : ℝ)*L)).deriv
    simpa only [hD] using h
  have hAvoid (i : ι) (n : ℤ) : avoid i ≠ s + (n : ℝ) * L := by
    intro he
    have h := hRegular (.inr (i,n)) 0 (by dsimp; linarith)
    apply h
    exact deriv_const _ _
  have hFinite (i : ι) : {t ∈ Icc u v | ∃ n : ℤ, θ i t = s + (n : ℝ)*L}.Finite := by
    have hInterval : IsCompact (Icc u v) := isCompact_Icc
    obtain ⟨m,hm⟩ := hInterval.bddBelow_image (hθ i).continuous.continuousOn
    obtain ⟨M,hM⟩ := hInterval.bddAbove_image (hθ i).continuous.continuousOn
    let I : Set ℤ := Icc ⌈(m-s)/L⌉ ⌊(M-s)/L⌋
    have hI : I.Finite := Set.finite_Icc _ _
    have hUnion : (⋃ n ∈ I, Icc u v ∩ θ i ⁻¹' {s + (n : ℝ)*L}).Finite :=
      hI.biUnion fun n _ => finite_regularHeight_preimage (hθ i) isCompact_Icc _ (fun t _ => hReg i n t)
    apply hUnion.subset
    rintro t ⟨ht,n,he⟩
    have hm' := hm (mem_image_of_mem (θ i) ht)
    have hM' := hM (mem_image_of_mem (θ i) ht)
    have hn : n∈I := by
      constructor
      · apply Int.ceil_le.mpr ((div_le_iff₀ hL).mpr _)
        linarith
      · apply Int.le_floor.mpr ((le_div_iff₀ hL).mpr _)
        linarith
    exact mem_iUnion₂.mpr ⟨n,hn,ht,he⟩
  exact ⟨s,hs,hReg,hAvoid,hFinite⟩

end WP.Spectral.RelativeGeodesic

/-! The original angular lift of a primitive contour detects at least
one meridian crossing, and a unique one leaves the full open lifted arc
between consecutive literal translates of the seam. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Find a crossing in the original open period when the original starting
point lies off the meridian. This also precludes termination at zero. -/
theorem exists_crossing_of_positive_original_angular_period
    (θ : ℝ → ℝ) (hθ : Continuous θ) {a s L : ℝ} (hL : 0<L)
    (hEnd : θ (a+1)=θ a+L) (hNo : ∀ n : ℤ, θ a≠s+(n:ℝ)*L) :
    ∃ t∈Ioo a (a+1), ∃ n : ℤ, θ t=s+(n:ℝ)*L := by
  let m : ℤ := ⌊(θ a-s)/L⌋
  have hLo : (m:ℝ)*L ≤ θ a-s := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hUpper : θ a-s < ((m:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hLo' : (m:ℝ)*L < θ a-s := by
    apply lt_of_le_of_ne hLo
    intro he
    exact hNo m (by linarith)
  let n : ℤ := m+1
  have hHit : s+(n:ℝ)*L∈Ioo (θ a) (θ (a+1)) := by
    rw [hEnd]
    dsimp only [n]
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
    rw [add_mul,one_mul] at hUpper
    exact ⟨by linarith,by linarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo (show a≤a+1 by linarith) hθ.continuousOn hHit
  exact ⟨t,ht,n,he⟩

/-- Cut at the actual unique intersection. The open lifted arc lies
strictly between that seam and its positive deck translate. -/
theorem original_arc_in_strip_of_unique_angular_crossing
    (θ : ℝ → ℝ) (hθ : Continuous θ) {a s L : ℝ} (hL : 0<L)
    (hA : θ a=s) (hB : θ (a+1)=s+L)
    (hNo : ∀ t∈Ioo a (a+1), θ t≠s ∧ θ t≠s+L) :
    MapsTo θ (Ioo a (a+1)) (Ioo s (s+L)) := by
  intro t ht
  have hNot := hNo t ht
  refine ⟨?_,?_⟩
  · by_contra! hl
    have hlt : θ t < s := lt_of_le_of_ne hl hNot.1
    have hs : s∈Ioo (θ t) (θ (a+1)) := ⟨hlt,by rw [hB]; linarith⟩
    obtain ⟨v,hv,hEq⟩ := intermediate_value_Ioo ht.2.le hθ.continuousOn hs
    exact (hNo v ⟨ht.1.trans hv.1,hv.2⟩).1 hEq
  · by_contra! hu
    have hlt : s+L < θ t := lt_of_le_of_ne hu hNot.2.symm
    have hs : s+L∈Ioo (θ a) (θ t) := ⟨by rw [hA]; linarith,hlt⟩
    obtain ⟨v,hv,hEq⟩ := intermediate_value_Ioo ht.1.le hθ.continuousOn hs
    exact (hNo v ⟨hv.1,hv.2.trans ht.2⟩).2 hEq

end WP.Spectral.RelativeGeodesic

/-! A meridional seam of the original hyperbolic cyclic cover has
only finitely many transverse contacts with each original lifted loop. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- The actual lift's positive original deck endpoint moves its angular
coordinate by the literal hyperbolic period without changing the radius. -/
theorem original_fermi_secant_chart_periodic_lift_step
    (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (q : ℝ → ℍ)
    (hDeck : ∀ t, q (t+1)=γ • q t) (t : ℝ) :
    originalFermiSecantChart (conjugator γ hγ) (q (t+1)) =
      originalFermiSecantChart (conjugator γ hγ) (q t) + (translationLength γ : ℂ) := by
  let frame := conjugator γ hγ
  let p := fermiCoordinates (frame⁻¹ • q t)
  have hRep : frame • fermiPoint p.1 p.2 = q t := by
    dsimp only [p]
    rw [fermiPoint_coordinates,smul_inv_smul]
  have hStep : γ • (frame • fermiPoint p.1 p.2) =
      frame • fermiPoint p.1 (p.2+translationLength γ) := by
    dsimp only [frame]
    rw [Axial.Deformation.action_via_conjugator, ←translationLength_eq_traceLength γ hγ,
      diagonal_smul, ←fermiPoint_shift]
  change originalFermiSecantChart frame (q (t+1)) = _
  rw [hDeck,←hRep,hStep,originalFermiSecantChart_point,originalFermiSecantChart_point]
  exact Complex.ext (by simp) (by simp)

/-- This seam uses the original conjugating frame and its literal deck
period. All its lifts are the actual Fermi meridians in the upper half-plane. -/
theorem exists_transverse_actual_fermi_cyclic_seam {ι : Type*} [Countable ι]
    (γ : SL(2,ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (q : ι → ℝ → ℍ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ))) {a b u v : ℝ} (hab : a < b) :
    let frame := conjugator γ hγ
    let L := translationLength γ
    let θ (i : ι) (t : ℝ) := (originalFermiSecantChart frame (q i t)).re
    let lines (s : ℝ) := ⋃ n : ℤ, range (fun r => frame • fermiPoint r (s + (n : ℝ)*L))
    ∃ s ∈ Ioo a b,
      (∀ i t, q i t∈lines s → deriv (θ i) t≠0) ∧
      (∀ i, q i u∉lines s) ∧
      ∀ i, {t∈Icc u v | q i t∈lines s}.Finite := by
  let frame := conjugator γ hγ
  let L := translationLength γ
  let θ (i : ι) (t : ℝ) := (originalFermiSecantChart frame (q i t)).re
  let lines (s : ℝ) := ⋃ n : ℤ, range (fun r => frame • fermiPoint r (s + (n : ℝ)*L))
  have hθ (i : ι) : ContDiff ℝ 1 (θ i) := by
    have h := Complex.reCLM.contDiff.comp (originalFermiSecantChart_contDiff_curve frame (q i) (hq i))
    exact h.of_le (by simp)
  have hMem (i : ι) (t s : ℝ) : q i t∈lines s ↔ ∃ n : ℤ, θ i t=s+(n : ℝ)*L := by
    constructor
    · intro ht
      obtain ⟨n,r,hr⟩ := mem_iUnion.mp ht
      refine ⟨n,?_⟩
      dsimp only [θ]
      rw [←hr,originalFermiSecantChart_point]
    · rintro ⟨n,hn⟩
      refine mem_iUnion.mpr ⟨n,(originalFermiSecantChart frame (q i t)).im,?_⟩
      apply (originalFermiSecantChart frame).injective
      rw [originalFermiSecantChart_point]
      exact Complex.ext hn.symm rfl
  obtain ⟨s,hs,hReg,hAvoid,hFin⟩ := exists_original_regular_angular_seam θ hθ
    (fun i => θ i u) (translationLength_pos γ hγ) hab (u := u) (v := v)
  refine ⟨s,hs,?_,?_,?_⟩
  · intro i t ht
    obtain ⟨n,hn⟩ := (hMem i t s).mp ht
    exact hReg i n t hn
  · intro i hi
    obtain ⟨n,hn⟩ := (hMem i u s).mp hi
    exact hAvoid i n hn
  · intro i
    apply (hFin i).subset
    rintro t ⟨ht,hc⟩
    exact ⟨ht,(hMem i t s).mp hc⟩

end WP.Spectral.RelativeGeodesic

noncomputable section

open Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- One actual regular meridian meets each original positively oriented
contour somewhere in its original open period. All contacts are transverse
and finite, and the original endpoints stay off this meridian. -/
theorem exists_actual_fermi_cyclic_meridian_with_finite_contacts {ι : Type*} [Countable ι]
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (q : ι → ℝ → ℍ)
    (hq : ∀ i, ContDiff ℝ ∞ (fun t => (q i t : ℂ)))
    (hDeck : ∀ i t, q i (t + 1) = γ • q i t) {a b : ℝ} (hab : a < b) :
    let frame := conjugator γ hγ
    let L := translationLength γ
    let θ (i : ι) (t : ℝ) := (originalFermiSecantChart frame (q i t)).re
    let meridian (s : ℝ) := ⋃ n : ℤ, range (fun r => frame • fermiPoint r (s + (n : ℝ) * L))
    ∃ s ∈ Ioo a b, (∀ i t, q i t ∈ meridian s → deriv (θ i) t ≠ 0) ∧
      (∀ i, q i 0 ∉ meridian s ∧ q i 1 ∉ meridian s) ∧
      ∀ i, {t ∈ Icc (0 : ℝ) 1 | q i t ∈ meridian s}.Finite ∧
        ∃ t ∈ Ioo (0 : ℝ) 1, q i t ∈ meridian s := by
  let frame := conjugator γ hγ
  let L := translationLength γ
  let θ (i : ι) (t : ℝ) := (originalFermiSecantChart frame (q i t)).re
  let meridian (s : ℝ) := ⋃ n : ℤ, range (fun r => frame • fermiPoint r (s + (n : ℝ) * L))
  obtain ⟨s, hs, hReg, hAvoid, hFin⟩ := exists_transverse_actual_fermi_cyclic_seam γ hγ q hq
    (u := 0) (v := 1) hab
  have hMem (i : ι) (t : ℝ) : q i t ∈ meridian s ↔ ∃ n : ℤ, θ i t = s + (n : ℝ) * L := by
    constructor
    · intro ht
      obtain ⟨n, r, hr⟩ := mem_iUnion.mp ht
      exact ⟨n, by dsimp only [θ]; rw [← hr, originalFermiSecantChart_point]⟩
    · rintro ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨n, (originalFermiSecantChart frame (q i t)).im, ?_⟩
      apply (originalFermiSecantChart frame).injective
      rw [originalFermiSecantChart_point]
      exact Complex.ext hn.symm rfl
  have hStep (i : ι) (t : ℝ) : θ i (t + 1) = θ i t + L := by
    exact congrArg Complex.re (original_fermi_secant_chart_periodic_lift_step γ hγ (q i) (hDeck i) t)
  refine ⟨s, hs, hReg, ?_, ?_⟩
  · intro i
    refine ⟨hAvoid i, fun h => ?_⟩
    obtain ⟨n, hn⟩ := (hMem i 1).mp h
    have hEnd : θ i 1 = θ i 0 + L := by simpa only [zero_add] using hStep i 0
    apply hAvoid i
    refine (hMem i 0).mpr ⟨n - 1, ?_⟩
    push_cast
    linarith only [hn, hEnd]
  · intro i
    refine ⟨hFin i, ?_⟩
    have hContinuous : Continuous (θ i) := Complex.continuous_re.comp
      ((originalFermiSecantChart_contDiff_curve frame (q i) (hq i)).continuous)
    obtain ⟨t, ht, n, hn⟩ := exists_crossing_of_positive_original_angular_period
      (θ i) hContinuous (translationLength_pos γ hγ) (hStep i 0)
      (fun m hm => hAvoid i ((hMem i 0).mpr ⟨m, hm⟩))
    exact ⟨t, by simpa only [zero_add] using ht, (hMem i t).mpr ⟨n, hn⟩⟩

end WP.Spectral.RelativeGeodesic
