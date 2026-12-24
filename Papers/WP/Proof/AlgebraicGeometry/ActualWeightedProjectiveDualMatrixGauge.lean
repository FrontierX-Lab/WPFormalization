import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveMatrixMarkedPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualDualNumberProjectiveMatrixReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericProjectiveDualGauge

/-! The actual projective action on independently evaluated coordinates detects gauge tangents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K L ι : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] (d : ℕ)

private abbrev ρ : K[ε] →ₐ[K] L[ε] := actualDualNumberCoefficientMap (Algebra.ofId K L)
local instance weightedProjectiveDualGaugeCoefficients :
    Algebra K[ε] L[ε] :=
  (ρ (K := K) (L := L)).toRingHom.toAlgebra

private abbrev red (M : Matrix ι ι K[ε]) := M.map (TrivSqZeroExt.fstHom K K K)
private abbrev con (M : Matrix ι ι K[ε]) := (red M).map (algebraMap K K[ε])
private abbrev disp (M : Matrix ι ι K[ε]) := M.map TrivSqZeroExt.snd
private abbrev up (v : ι → L) : ι → L[ε] := fun i => inl (v i)
private abbrev W := weightedHomogeneousSubmodule K[ε] (fun _ : ι => d)
local instance weightedProjectiveDualMatrixGaugeGrading :
    GradedAlgebra (W (K := K) (ι := ι) d) :=
  weightedGradedAlgebra _ _

omit [IsAlgClosed K] in
private theorem red_mul (M N : Matrix ι ι K[ε]) (h : M * N = 1) : red M * red N = 1 := by
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one (TrivSqZeroExt.fstHom K K K) (map_zero _) (map_one _)

omit [IsAlgClosed K] in
private theorem con_mul (M N : Matrix ι ι K[ε]) (h : M * N = 1) : con M * con N = 1 := by
  rw [← Matrix.map_mul, red_mul M N h]
  exact Matrix.map_one (algebraMap K K[ε]) (map_zero _) (map_one _)

omit [IsAlgClosed K] [DecidableEq ι] in
private theorem constant_coordinate (M : Matrix ι ι K[ε]) (v : ι → L) (j : ι) :
    ((con M).map (algebraMap K[ε] L[ε]) *ᵥ up v) j =
      inl (((red M).map (algebraMap K L) *ᵥ v) j) := by
  apply TrivSqZeroExt.ext
  · have hf :
      (((con M).map (algebraMap K[ε] L[ε]) *ᵥ up v) j).fst =
        (((con M).map (fun z => algebraMap K L z.fst)) *ᵥ v) j :=
      actualDualNumberProjectiveMatrixReadout_fst (con M) v j
    have hm : (con M).map (fun z => algebraMap K L z.fst) =
        (red M).map (algebraMap K L) :=
      Matrix.ext fun _ _ => rfl
    rw [hm] at hf
    exact hf
  · have hs :
      (((con M).map (algebraMap K[ε] L[ε]) *ᵥ up v) j).snd =
        (((con M).map (fun z => algebraMap K L z.snd)) *ᵥ v) j :=
      actualDualNumberProjectiveMatrixReadout_snd (con M) v j
    have hm : (con M).map (fun z => algebraMap K L z.snd) = 0 := by
      ext i k
      change algebraMap K L (inl ((red M) i k) : K[ε]).snd = 0
      rw [snd_inl, map_zero]
    rw [hm, zero_mulVec] at hs
    exact hs

omit [IsAlgClosed K] [Fintype ι] [DecidableEq ι] in
private theorem chartUnit (v : ι → L) (i : ι) (hi : v i ≠ 0) :
    IsUnit (aeval (up v) (X i : MvPolynomial ι K[ε])) := by
  rw [aeval_X, TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_inl]
  exact isUnit_iff_ne_zero.mpr hi

private def chart (v : ι → L[ε]) (k : ι)
    (hk : IsUnit (aeval v (X k : MvPolynomial ι K[ε]))) (hd : 0 < d) :
    Spec (CommRingCat.of L[ε]) ⟶ Proj (W (K := K) (ι := ι) d) :=
  actualWeightedProjectiveChartPoint (R := K[ε]) (S := L[ε]) d v hk
    (isWeightedHomogeneous_X K[ε] (fun _ : ι => d) k) hd

set_option maxHeartbeats 1500000 in
-- Both projective actions are read on the same transformed chart, so the cross product is literal.
/-- The actual lifted and reduced projective actions at an independent
coordinate vector agree only when the original gauge displacement is zero. -/
theorem actualWeightedProjectiveDualMatrixGauge_displacement_eq_zero (hd : 0 < d)
    (v : ι → L) (hv : LinearIndependent K v) (k : ι) (hk : v k ≠ 0)
    (M N : Matrix ι ι K[ε]) (hMN : M * N = 1) (hNM : N * M = 1)
    (i j : ι) (hg : M i j = 1)
    (h : let p := chart (K := K) d (up v) k (chartUnit v k hk) hd
         p ≫ (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom =
           p ≫ (actualWeightedProjectiveMatrixIso d (con M) (con N)
             (con_mul M N hMN) (con_mul N M hNM)).hom) : disp M = 0 := by
  let A := red M
  let Ai := red N
  let u := A.map (algebraMap K L) *ᵥ v
  have hu : u ≠ 0 := by
    intro h0
    have hi : Ai.map (algebraMap K L) * A.map (algebraMap K L) = 1 := by
      rw [← Matrix.map_mul, red_mul N M hNM]
      exact Matrix.map_one (algebraMap K L) (map_zero _) (map_one _)
    have hz := congrArg (fun w => Ai.map (algebraMap K L) *ᵥ w) h0
    change Ai.map (algebraMap K L) *ᵥ (A.map (algebraMap K L) *ᵥ v) =
      Ai.map (algebraMap K L) *ᵥ 0 at hz
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.mulVec_zero] at hz
    exact hk (congrFun hz k)
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hu
  let w := (M.map (algebraMap K[ε] L[ε])) *ᵥ up v
  let w₀ := ((con M).map (algebraMap K[ε] L[ε])) *ᵥ up v
  have h₀ (a : ι) : w₀ a = (inl (u a) : L[ε]) := constant_coordinate M v a
  have hwr : (w p).fst = u p := actualDualNumberProjectiveMatrixReadout_fst M v p
  have hUnit : IsUnit (aeval w (X p : MvPolynomial ι K[ε])) := by
    rw [aeval_X, TrivSqZeroExt.isUnit_iff_isUnit_fst, hwr]
    exact isUnit_iff_ne_zero.mpr hp
  have hUnit₀ : IsUnit (aeval w₀ (X p : MvPolynomial ι K[ε])) := by
    rw [aeval_X, h₀, TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_inl]
    exact isUnit_iff_ne_zero.mpr hp
  have hLeft := actualWeightedProjectiveMatrixIso_chartPoint d hd M N hMN hNM
    (up v) k p (chartUnit v k hk) hUnit
  have hRight := actualWeightedProjectiveMatrixIso_chartPoint d hd (con M) (con N)
    (con_mul M N hMN) (con_mul N M hNM) (up v) k p (chartUnit v k hk) hUnit₀
  dsimp only [chart] at h
  have hPoint := hLeft.symm.trans (h.trans hRight)
  have hCross (l : ι) : w l * (inl (u p) : L[ε]) = inl (u l) * w p := by
    have hc := actualWeightedProjectiveChartPoint_cross d w w₀ p hUnit hUnit₀ hd hPoint l
    simpa only [h₀] using hc
  have hSnd (l : ι) : (w l).snd = ((disp M).map (algebraMap K L) *ᵥ v) l :=
    actualDualNumberProjectiveMatrixReadout_snd M v l
  have hA : A i j = 1 := congrArg TrivSqZeroExt.fst hg
  have hB : disp M i j = 0 := congrArg TrivSqZeroExt.snd hg
  exact actualGenericProjectiveDualGauge_displacement_eq_zero v hv ⟨k, hk⟩
    A Ai (disp M) (red_mul M N hMN) (red_mul N M hNM) w hSnd p hp hCross i j hA hB

/-- The same displacement test accepts the two literal matrices obtained
from the constant lift of the original parameter point. -/
theorem actualWeightedProjectiveDualMatrixGauge_displacement_of_comparison (hd : 0 < d)
    (v : ι → L) (hv : LinearIndependent K v) (k : ι) (hk : v k ≠ 0)
    (M N M' N' : Matrix ι ι K[ε]) (hMN : M * N = 1) (hNM : N * M = 1)
    (hMN' : M' * N' = 1) (hNM' : N' * M' = 1)
    (hM : M' = con M) (hN : N' = con N) (i j : ι) (hg : M i j = 1)
    (h : let p := chart (K := K) d (up v) k (chartUnit v k hk) hd
         p ≫ (actualWeightedProjectiveMatrixIso d M N hMN hNM).hom =
           p ≫ (actualWeightedProjectiveMatrixIso d M' N' hMN' hNM').hom) : disp M = 0 := by
  have he := actualWeightedProjectiveMatrixIso_congr d hMN' hNM'
    (con_mul M N hMN) (con_mul N M hNM) hM hN
  dsimp only at h
  rw [he] at h
  exact actualWeightedProjectiveDualMatrixGauge_displacement_eq_zero d hd v hv k hk
    M N hMN hNM i j hg h

end WP.AlgebraicGeometry.MarkedCurves
