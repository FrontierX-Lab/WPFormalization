import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasCoverage

/-! Real coordinates on the smooth chart diagram, in the dimension used
by the real de Rham ring and the first Chern classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology
open scoped ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

abbrev RealModel (d : ℕ) := RealChartPoint (2 * d)

/-- Adjacent real entries are the real and imaginary parts, in this order. -/
def complexify (d : ℕ) : RealModel d ≃L[ℝ] Model d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => (x ⟨2 * i.val, by omega⟩ : ℂ) +
        (x ⟨2 * i.val + 1, by omega⟩ : ℂ) * Complex.I
      invFun := fun y j => if j.val % 2 = 0 then (y ⟨j.val / 2, by omega⟩).re
        else (y ⟨j.val / 2, by omega⟩).im
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
        ring
      map_smul' := by
        intro r x
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.real_smul, mul_add, mul_assoc]
      left_inv := by
        intro x
        funext j
        dsimp only
        by_cases h : j.val % 2 = 0
        · rw [ite_eq_left h]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
            neg_zero, add_zero]
          exact congrArg x (Fin.ext (by simp only; omega))
        rw [ite_eq_right h]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
          zero_add]
        exact congrArg x (Fin.ext (by simp only; omega))
      right_inv := by
        intro y
        funext i
        have h₁ : (⟨2 * i.val / 2, by omega⟩ : Fin d) = i := Fin.ext (by simp only; omega)
        have h₂ : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin d) = i := Fin.ext (by simp only; omega)
        simp only [show 2 * i.val % 2 = 0 by omega, ite_true,
          show (2 * i.val + 1) % 2 ≠ 0 by omega, ite_false, h₁, h₂]
        exact Complex.re_add_im _ }

theorem complexify_apply (d : ℕ) (x : RealModel d) (i : Fin d) :
    complexify d x i = (x ⟨2 * i.val, by omega⟩ : ℂ) +
      (x ⟨2 * i.val + 1, by omega⟩ : ℂ) * Complex.I := rfl

theorem complexify_one (x : RealModel 1) :
    complexify 1 x 0 = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := rfl

theorem complexify_basis_one :
    (fun i : Fin 2 => complexify 1 (Pi.basisFun ℝ (Fin 2) i) 0) = ![1, Complex.I] := by
  funext i
  fin_cases i <;> simp [complexify_one, Pi.basisFun_apply]

variable {I A : Type} {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (e : H ≃L[ℝ] E)

def changeChart {S : Scheme.{0}} {p : S ⟶ ground} {U : Set E} (X : ComplexPointChart p U) :
    ComplexPointChart p (e ⁻¹' U) where
  point y := X.point ⟨e y, y.property⟩
  overBase y := X.overBase ⟨e y, y.property⟩
  gens := X.gens
  generate := X.generate
  smooth r hr := by
    apply ((X.smooth r hr).comp e.contDiff.contDiffOn (Set.mapsTo_preimage e U)).congr
    intro x hx
    rw [complexRegularValue_on _ _ hx]
    exact (complexRegularValue_on X.point r (show e x ∈ U from hx)).symm

def changeDiagram (C : OpenSmoothChartArrows I A E) : OpenSmoothChartArrows I A H where
  chart i := e ⁻¹' C.chart i
  chartOpen i := (C.chartOpen i).preimage e.continuous
  source := C.source
  target := C.target
  overlap a := e ⁻¹' C.overlap a
  overlapOpen a := (C.overlapOpen a).preimage e.continuous
  overlapSub a := Set.preimage_mono (C.overlapSub a)
  arrow a := e.symm ∘ C.arrow a ∘ e
  mapsTo a z hz := by
    change e (e.symm (C.arrow a (e z))) ∈ C.chart (C.target a)
    rw [e.apply_symm_apply]
    exact C.mapsTo a hz
  smooth a := e.symm.contDiff.comp_contDiffOn ((C.smooth a).comp e.contDiff.contDiffOn
    (Set.mapsTo_preimage e _))

def changeMarked {C : OpenSmoothChartArrows I A E} (X : MarkedComplexCharts C g n) :
    MarkedComplexCharts (changeDiagram e C) g n where
  B := X.B
  base := X.base
  family := X.family
  chart i := changeChart e (X.chart i)
  W := X.W
  span := X.span
  comparison a := changeChart e (X.comparison a)
  source a z hz := X.source a (e z) hz
  target a z hz := by
    refine (X.target a (e z) hz).trans ?_
    apply congrArg (X.chart (C.target a)).point
    apply Subtype.ext
    exact (e.apply_symm_apply _).symm

namespace Pieces

variable {Y : ι → Family g n} {P : Pieces Y d} (R : P.Pairs)
    [∀ i, LocallyOfFiniteType (Y i).ground]

abbrev realDiagram := changeDiagram (complexify d) (diagram R)

def realMarked : MarkedComplexCharts (realDiagram R) g n :=
  changeMarked (complexify d) (marked R)

def realFrames (k : Fin n) : (realMarked R).Frames k := frames R k

abbrev realCurve (i : Index Y) (x : (realDiagram R).chart i) :=
  cartesianStableFamily ((realMarked R).family i) (((realMarked R).chart i).point x)

theorem real_covers (hY : StableMarkedFamilyOver.chartAtlas Y)
    (D : StableMarkedCurveFamily ground g n) :
    ∃ (i : Index Y) (x : (realDiagram R).chart i), Nonempty (D ⟶ realCurve R i x) := by
  obtain ⟨i, z, hz, h⟩ := P.covers hY D
  let e := complexify d
  have hx : e.symm z ∈ (realDiagram R).chart i := by
    change e (e.symm z) ∈ (P i).coordinates.domain
    rwa [e.apply_symm_apply]
  refine ⟨i, ⟨e.symm z, hx⟩, ?_⟩
  change Nonempty (D ⟶ P.curve i (e (e.symm z)))
  rwa [e.apply_symm_apply]

theorem real_overlap_iff (i j : Index Y) (x : (realDiagram R).chart i)
    (y : (realDiagram R).chart j) :
    Nonempty (realCurve R i x ⟶ realCurve R j y) ↔
      ∃ a : Arrow R, a.i = i ∧ a.j = j ∧ x.val ∈ (realDiagram R).overlap a ∧
        (realDiagram R).arrow a x.val = y.val := by
  let e := complexify d
  change Nonempty (P.curve i (e x.val) ⟶ P.curve j (e y.val)) ↔ _
  rw [overlap_iff R (i := i) (j := j) (x := e x.val) (y := e y.val) x.property y.property]
  apply exists_congr
  intro a
  simp only [realDiagram, changeDiagram, e, Function.comp_apply, Set.mem_preimage,
    ContinuousLinearEquiv.symm_apply_eq]

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
