import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrbitalExtension
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.ActualShortCoreSimpleComparison
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital

/-! The real and imaginary parts of the literal compact-frequency heat
orbital sum are the original finite-support statistics from Appendices T–U. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Joint
open WP.V5.Spectral WP.Task2.CoefficientsWindows WP.V5.Stage1.RegularizedHeat.HeatExpectation
open scoped MatrixGroups UpperHalfPlane BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,a} G H)
  (AC : AmbientCurveCompatibility A T) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0))
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hf : OrbitSurface.area l.group univ ≠ ⊤)

private theorem sum_actual_repetitions {M : Type*} [AddCommMonoid M]
    (R : ℝ) (f : Classes.Primitive l.group → ℕ → M) :
    ∑ p ∈ actualRepetitions l.group hf R, f p.1 p.2 =
      ∑ γ ∈ ActualSurface.shortClassesOfFiniteArea l.group hf R,
        ∑ k ∈ Finset.range (Nat.floor (R / Classes.length l.group γ)), f γ k := by
  classical
  unfold actualRepetitions
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro γ hγ
    rw [Finset.sum_image]
    intro i hi j hj he
    exact congrArg Prod.snd he
  · intro γ hγ δ hδ hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,he'⟩ := Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst (he.trans he'.symm))

private theorem sum_range_shift_to_Icc {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.range N, f (k + 1)) = ∑ k ∈ Finset.Icc 1 N, f k := by
  classical
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi j hj he
    omega
  · intro i hi
    have h := Finset.mem_Icc.mp hi
    exact ⟨i-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl

include AC hf in
private theorem actual_repetition_projected_orbital
    (R : ℝ) (f : ℝ → ℝ) :
    (∑ p ∈ actualRepetitions l.group hf R,
      Classes.length l.group p.1 * f (((p.2 : ℝ) + 1) * Classes.length l.group p.1) /
        Real.sinh (((p.2 : ℝ) + 1) * Classes.length l.group p.1 / 2)) =
    huangPrimitiveOrbital H X f R := by
  classical
  let e := ambientPrimitiveClassEquiv A T AC X l
  have hMap : (H.shortPrimitive X R).map e.toEmbedding =
      ActualSurface.shortClassesOfFiniteArea l.group hf R := by
    ext γ
    constructor
    · intro hγ
      obtain ⟨δ,hδ,rfl⟩ := Finset.mem_map.mp hγ
      apply (ActualSurface.mem_shortClassesOfFiniteArea l.group hf R (e δ)).mpr
      change Classes.length l.group (e δ) ≤ R
      rw [show Classes.length l.group (e δ) = H.length δ from ambientPrimitiveClassEquiv_length A T AC X l δ]
      exact (H.mem_shortPrimitive X R δ).mp hδ
    · intro hγ
      have hl := (ActualSurface.mem_shortClassesOfFiniteArea l.group hf R γ).mp hγ
      have he : Classes.length l.group (e (e.symm γ)) = H.length (e.symm γ) :=
        ambientPrimitiveClassEquiv_length A T AC X l (e.symm γ)
      rw [e.apply_symm_apply] at he
      refine Finset.mem_map.mpr ⟨e.symm γ,(H.mem_shortPrimitive X R _).mpr ?_,e.apply_symm_apply γ⟩
      exact he ▸ hl
  rw [sum_actual_repetitions (A:=A) (X:=X) (l:=l) hf R
    (fun γ k => Classes.length l.group γ * f (((k : ℝ) + 1) * Classes.length l.group γ) /
      Real.sinh (((k : ℝ) + 1) * Classes.length l.group γ / 2)), ←hMap, Finset.sum_map]
  unfold huangPrimitiveOrbital
  apply Finset.sum_congr rfl
  intro γ hγ
  have he : Classes.length l.group (e γ) = H.length γ :=
    ambientPrimitiveClassEquiv_length A T AC X l γ
  simp only [Equiv.toEmbedding_apply,he]
  simpa only [Nat.cast_add,Nat.cast_one] using
    sum_range_shift_to_Icc (Nat.floor (R / H.length γ)) (fun k : ℕ =>
      H.length γ * f ((k : ℝ) * H.length γ) / Real.sinh ((k : ℝ) * H.length γ / 2))

include AC hf in
/-- No orientation factor is lost in the compact spectral trace transfer:
both components of the native heat statistic are the established actual
Huang orbital statistic with the corresponding real test. -/
theorem actual_compact_heat_orbital_components
    (R : ℝ) (χ : ℝ → ℝ) (z : ℂ) :
    (actualCompactHeatOrbital l.group hf R χ z).re =
      huangPrimitiveOrbital H X (fun u => χ u * (geodesicHeatKernel z u).re) R ∧
    (actualCompactHeatOrbital l.group hf R χ z).im =
      huangPrimitiveOrbital H X (fun u => χ u * (geodesicHeatKernel z u).im) R := by
  constructor
  · rw [←actual_repetition_projected_orbital A T AC X l hf R]
    unfold actualCompactHeatOrbital
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Complex.div_ofReal_re,Complex.mul_re]
    push_cast
    simp
    ring
  · rw [←actual_repetition_projected_orbital A T AC X l hf R]
    unfold actualCompactHeatOrbital
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Complex.div_ofReal_im,Complex.mul_im]
    push_cast
    simp
    ring

end WP.V5.Stage1.RegularizedHeat
