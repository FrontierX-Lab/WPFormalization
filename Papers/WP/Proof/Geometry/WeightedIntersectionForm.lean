import Papers.WP.Proof.Analysis.HodgeIndexLinearAlgebra

/-! Actual bilinear forms obtained by multiplying in a commutative real algebra
and applying a linear functional. The signature is a geometric obligation when
this algebra is eventually instantiated by genuine divisor classes. -/
noncomputable section
namespace WP.NefFoundations

variable {V A : Type*} [AddCommGroup V] [Module ℝ V]
  [CommRing A] [Algebra ℝ A]

def weightedIntersectionBilin (ι : V →ₗ[ℝ] A) (I : A →ₗ[ℝ] ℝ) (w : A) :
    LinearMap.BilinForm ℝ V where
  toFun x :=
    { toFun := fun y => I (ι x*ι y*w)
      map_add' := by intro y z; simp only [map_add,mul_add,add_mul]
      map_smul' := by
        intro r y
        simp only [map_smul,mul_smul_comm,smul_mul_assoc,RingHom.id_apply] }
  map_add' := by
    intro x y
    ext z
    simp only [map_add,add_mul,LinearMap.add_apply]
    rfl
  map_smul' := by
    intro r x
    ext y
    simp only [map_smul,smul_mul_assoc,LinearMap.smul_apply,RingHom.id_apply]
    rfl

lemma weightedIntersectionBilin_apply (ι : V →ₗ[ℝ] A) (I : A →ₗ[ℝ] ℝ)
    (w : A) (x y : V) : weightedIntersectionBilin ι I w x y=I (ι x*ι y*w) := rfl

lemma weightedIntersectionBilin_symm (ι : V →ₗ[ℝ] A) (I : A →ₗ[ℝ] ℝ) (w : A) :
    (weightedIntersectionBilin ι I w).IsSymm := by
  constructor
  intro x y
  change I (ι x*ι y*w)=I (ι y*ι x*w)
  rw [mul_comm (ι x) (ι y)]

lemma weighted_intersection_reverse_cauchy_schwarz [FiniteDimensional ℝ V]
    (ι : V →ₗ[ℝ] A) (I : A →ₗ[ℝ] ℝ) (w : A)
    (hindex : sigPos (weightedIntersectionBilin ι I w).toQuadraticMap ≤ 1)
    (x y : V) (hx : 0≤I (ι x*ι x*w)) :
    I (ι x*ι x*w)*I (ι y*ι y*w) ≤ (I (ι x*ι y*w))^2 :=
  reverse_cauchy_schwarz_of_nonneg _ (weightedIntersectionBilin_symm ι I w) hindex x y hx

/-- Exactly the adjacent-degree mixed-power inequality, deduced from the
actual weighted quadratic form's inertia index, rather than assumed as a law. -/
theorem mixed_power_logconcavity_of_signature [FiniteDimensional ℝ V]
    (ι : V →ₗ[ℝ] A) (I : A →ₗ[ℝ] ℝ) (x y : V) (d k : ℕ)
    (hk : 1≤k) (hkd : k<d)
    (hindex : sigPos (weightedIntersectionBilin ι I
      ((ι x)^(d-(k+1))*(ι y)^(k-1))).toQuadraticMap ≤ 1)
    (hleft : 0≤I ((ι x)^(d-(k-1))*(ι y)^(k-1))) :
    I ((ι x)^(d-(k-1))*(ι y)^(k-1))*
      I ((ι x)^(d-(k+1))*(ι y)^(k+1)) ≤
        (I ((ι x)^(d-k)*(ι y)^k))^2 := by
  have hd : d-(k-1)=(d-(k+1))+2 := by omega
  have hd' : d-k=(d-(k+1))+1 := by omega
  have hk' : k=(k-1)+1 := by omega
  have hk'' : k+1=(k-1)+2 := by omega
  have he₀ : ι x*ι x*((ι x)^(d-(k+1))*(ι y)^(k-1)) =
      (ι x)^(d-(k-1))*(ι y)^(k-1) := by
    rw [hd,pow_add]
    ring
  have he₁ : ι y*ι y*((ι x)^(d-(k+1))*(ι y)^(k-1)) =
      (ι x)^(d-(k+1))*(ι y)^(k+1) := by
    rw [hk'',pow_add]
    ring
  have he₂ : ι x*ι y*((ι x)^(d-(k+1))*(ι y)^(k-1)) =
      (ι x)^(d-k)*(ι y)^k := by
    calc
      _ = ((ι x)^(d-(k+1))*ι x)*((ι y)^(k-1)*ι y) := by ring
      _ = (ι x)^((d-(k+1))+1)*(ι y)^((k-1)+1) := by rw [pow_succ,pow_succ]
      _ = _ := by rw [←hd',←hk']
  have h := weighted_intersection_reverse_cauchy_schwarz ι I
    ((ι x)^(d-(k+1))*(ι y)^(k-1)) hindex x y (by simpa only [he₀] using hleft)
  simpa only [he₀,he₁,he₂] using h

end WP.NefFoundations
