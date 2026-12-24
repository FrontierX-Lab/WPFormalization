import Papers.WP.Proof.Geometry.ActualTrimmedVarianceRestriction.ActualTrimmedAverageVariance
import Papers.WP.Proof.Spectral.NormalWeakH1LinearOperations.Distribution

/-! Centering preserves the SAME complete period-one H1 trace object, using
the original smooth sequence minus a constant and its unchanged derivatives.
Neither endpoint trace is replaced by a newly chosen trace. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem cylinder_H1_traces_sub_const (lo hi : ℝ) (f gx gy : Plane → ℂ)
    (qL qR : ℝ → ℂ) (ht : hasCylinderH1Traces lo hi f gx gy qL qR) (c : ℂ) :
    hasCylinderH1Traces lo hi (fun p => f p - c) gx gy
      (fun theta => qL theta - c) (fun theta => qR theta - c) := by
  obtain ⟨hw, hp, hpx, hpy, hf, hx, hy, hqL, hqR, seq, hs, hc, hL, hR⟩ := ht
  have hopen : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)
  have hwc : WeakGradientOn (openCylinder lo hi) (fun p => f p - c) gx gy := by
    have h := WP.V5.Spectral.WeakLinear.weak_add hopen hw
      (weakGradientOn_const (openCylinder lo hi) (-c))
    convert h using 1 <;> funext p <;> simp only [Pi.add_apply, add_zero]
  have hconst : MemLp (fun _ : Plane => c) 2 (cylinderMeasure lo hi) :=
    continuous_memLp_modeCell lo hi _ continuous_const
  have hcircle : MemLp (fun _ : ℝ => c) 2 circleMeasure :=
    continuous_circle_memLp _ continuous_const
  let s : ℕ → Plane → ℂ := fun n p => seq n p - c
  have hsx (n : ℕ) : cylinderDX (s n) = cylinderDX (seq n) := by
    funext p
    simp only [s, cylinderDX, fderiv_sub_const]
  have hsy (n : ℕ) : cylinderDY (s n) = cylinderDY (seq n) := by
    funext p
    simp only [s, cylinderDY, fderiv_sub_const]
  refine ⟨hwc, fun r theta => congrArg (fun z => z - c) (hp r theta), hpx, hpy,
    hf.sub hconst, hx, hy, hqL.sub hcircle, hqR.sub hcircle, s, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hs n).1.sub contDiff_const,
      fun r theta => congrArg (fun z => z - c) ((hs n).2 r theta)⟩
  · have hd (n : ℕ) : cylinderH1Distance lo hi (s n) (cylinderDX (s n))
        (cylinderDY (s n)) (fun p => f p - c) gx gy =
          cylinderH1Distance lo hi (seq n) (cylinderDX (seq n)) (cylinderDY (seq n)) f gx gy := by
      have he : s n - (fun p => f p - c) = seq n - f := by
        funext p
        simp only [s, Pi.sub_apply]
        abel
      simp only [cylinderH1Distance, hsx, hsy, he]
    exact hc.congr' (Eventually.of_forall fun n => (hd n).symm)
  · have he (n : ℕ) : (fun theta => s n (lo, theta) - (qL theta - c)) =
        (fun theta => seq n (lo, theta) - qL theta) := by
      funext theta
      dsimp only [s]
      abel
    simpa only [cylinderTraceConverges, he] using hL
  · have he (n : ℕ) : (fun theta => s n (hi, theta) - (qR theta - c)) =
        (fun theta => seq n (hi, theta) - qR theta) := by
      funext theta
      dsimp only [s]
      abel
    simpa only [cylinderTraceConverges, he] using hR

end WP.V5.Stage1.FermiCollar
