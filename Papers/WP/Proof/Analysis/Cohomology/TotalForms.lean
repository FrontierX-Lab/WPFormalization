import Papers.WP.Proof.Analysis.Cohomology.GradedWedge

/-! The total space of actual projective differential forms. Its multiplication
uses the genuine scalar-form and one-form exterior products already proved. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open SmoothForms ProjectiveDeRham ContinuousAlternatingMap
open scoped ContDiff

theorem zeroForm_ext_value (a b : ℂ [⋀^Fin 0]→L[ℝ] ℂ) (h : zeroValue a = zeroValue b) : a = b := by
  ext v
  have he : v = (Fin.elim0 : Fin 0 → ℂ) := Subsingleton.elim _ _
  rw [he]
  exact h

theorem oneForm_ext_basis (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ)
    (h1 : a (fun _ => 1) = b (fun _ => 1))
    (hI : a (fun _ => Complex.I) = b (fun _ => Complex.I)) : a = b := by
  have hh : oneAsLinear a = oneAsLinear b := by
    ext z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp only [Complex.real_smul, mul_one]; exact (Complex.re_add_im z).symm
    rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      oneAsLinear_apply, oneAsLinear_apply, oneAsLinear_apply, oneAsLinear_apply, h1, hI]
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).symm.injective hh

def constantFunction (c : ℂ) : atlasForms 0 := by
  refine ⟨fun _ => ⟨fun _ : ℂ => constOfIsEmpty ℝ ℂ (Fin 0) c, ?_⟩, ?_⟩
  · change ContDiff ℝ ∞ (fun _ : ℂ => constOfIsEmpty ℝ ℂ (Fin 0) c)
    exact contDiff_const
  · intro i j z hz
    ext v
    rfl

@[simp] theorem constantFunction_value (c : ℂ) (i : Bool) (z : ℂ) :
    scalarCoefficient ((constantFunction c).val i) z = c := rfl

/-- The actual graded components, with no replacement of any form space. -/
def TotalForm := atlasForms 0 × (atlasForms 1 × atlasForms 2)

instance : AddCommGroup TotalForm := inferInstanceAs (AddCommGroup (atlasForms 0 × (atlasForms 1 × atlasForms 2)))
instance : Module ℝ TotalForm := inferInstanceAs (Module ℝ (atlasForms 0 × (atlasForms 1 × atlasForms 2)))

def component0 (a : TotalForm) : atlasForms 0 := a.1
def component1 (a : TotalForm) : atlasForms 1 := a.2.1
def component2 (a : TotalForm) : atlasForms 2 := a.2.2

def totalMul (a b : TotalForm) : TotalForm :=
  (scalarProduct a.1 b.1,
    scalarProduct a.1 b.2.1 + scalarProduct b.1 a.2.1,
    scalarProduct a.1 b.2.2 + scalarProduct b.1 a.2.2 + wedgeOne a.2.1 b.2.1)

instance : Mul TotalForm := ⟨totalMul⟩
instance : One TotalForm := ⟨(constantFunction 1, 0, 0)⟩
instance : NatCast TotalForm := ⟨fun n => (constantFunction n, 0, 0)⟩
instance : IntCast TotalForm := ⟨fun n => (constantFunction n, 0, 0)⟩
instance : Pow TotalForm ℕ where pow a n := npowRec n a

/-- The actual exterior differential in the total form space. Degree-two
differentials vanish by the already proved real dimension theorem. -/
def totalDifferential : TotalForm →ₗ[ℝ] TotalForm where
  toFun a := (0, atlasDifferential 0 a.1, atlasDifferential 1 a.2.1)
  map_add' a b := by
    change (0, atlasDifferential 0 (a.1 + b.1), atlasDifferential 1 (a.2.1 + b.2.1)) = _
    simp only [map_add]
    apply Prod.ext
    · exact (zero_add (0 : atlasForms 0)).symm
    · rfl
  map_smul' r a := by
    change (0, atlasDifferential 0 (r • a.1), atlasDifferential 1 (r • a.2.1)) = _
    simp only [map_smul]
    apply Prod.ext
    · exact (smul_zero r : r • (0 : atlasForms 0) = 0).symm
    · rfl

theorem totalDifferential_squared (a : TotalForm) : totalDifferential (totalDifferential a) = 0 := by
  change (0, atlasDifferential 0 0, atlasDifferential 1 (atlasDifferential 0 a.1)) = (0, 0, 0)
  rw [_root_.map_zero, atlasDifferential_squared]

def totalParity (a : TotalForm) : TotalForm := (a.1, -a.2.1, a.2.2)

theorem totalParity_involutive : Function.Involutive totalParity := by
  intro a
  change (a.1, - -a.2.1, a.2.2) = a
  rw [neg_neg]
  rfl

theorem totalDifferential_odd (a : TotalForm) :
    totalDifferential (totalParity a) = -totalParity (totalDifferential a) := by
  change (0, atlasDifferential 0 a.1, atlasDifferential 1 (-a.2.1)) =
    (-0, - -atlasDifferential 0 a.1, -atlasDifferential 1 a.2.1)
  rw [map_neg, neg_zero, neg_neg]

end WP.Geometry.ProjectiveWedge
