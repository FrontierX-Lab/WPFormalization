import Mathlib

/-! Linear algebra underlying the Hodge-index proof of Khovanskii--Teissier.
These theorems concern actual real bilinear forms and their Mathlib signature.
No projective variety, divisor class, or nef intersection law is postulated. -/
noncomputable section
namespace WP.NefFoundations

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma symmetric_bilinear_pair_expansion (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (x y : V) (a b : ℝ) :
    B (a • x+b • y) (a • x+b • y) =
      a^2*B x x+2*a*b*B x y+b^2*B y y := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hB.eq y x]
  ring

lemma orthogonal_positive_pair_linearIndependent (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (x y : V) (hx : 0<B x x) (hy : 0<B y y)
    (hxy : B x y=0) : LinearIndependent ℝ ![x,y] := by
  rw [LinearIndependent.pair_iff]
  intro a b he
  have ha := congrArg (fun z => B z x) he
  have hb := congrArg (fun z => B z y) he
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    map_zero,hB.eq y x,hxy,mul_zero,add_zero,zero_add] at ha hb
  exact ⟨(mul_eq_zero.mp ha).resolve_right hx.ne', (mul_eq_zero.mp hb).resolve_right hy.ne'⟩

lemma orthogonal_positive_span_posDef (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (x y : V) (hx : 0<B x x) (hy : 0<B y y)
    (hxy : B x y=0) :
    (B.toQuadraticMap.restrict (Submodule.span ℝ ({x,y}:Set V))).PosDef := by
  intro z hz
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp z.property
  have hn : a≠0 ∨ b≠0 := by
    by_contra h
    simp only [not_or,not_not] at h
    apply hz
    apply Subtype.ext
    change z.val=(0:V)
    simpa only [h.1,h.2,zero_smul,zero_add] using he.symm
  change 0<B z.val z.val
  rw [←he,symmetric_bilinear_pair_expansion B hB,hxy,mul_zero,add_zero]
  rcases hn with ha | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero ha) hx)
      (mul_nonneg (sq_nonneg _) hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hx.le)
      (mul_pos (sq_pos_of_ne_zero hb) hy)

lemma orthogonal_nonpos_of_sigPos_le_one [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (hindex : sigPos B.toQuadraticMap ≤ 1)
    (x y : V) (hx : 0<B x x) (hxy : B x y=0) : B y y ≤ 0 := by
  by_contra h
  have hy : 0<B y y := lt_of_not_ge h
  have hlin := orthogonal_positive_pair_linearIndependent B hB x y hx hy hxy
  have hdim : Module.finrank ℝ (Submodule.span ℝ ({x,y}:Set V))=2 := by
    have he := finrank_span_eq_card hlin
    have hr : Set.range (![x,y] : Fin 2 → V) = {x,y} := by
      ext z
      simp [or_comm]
    rw [hr] at he
    exact he
  have hpos := orthogonal_positive_span_posDef B hB x y hx hy hxy
  have hle := le_sigPos_of_posDef B.toQuadraticMap hpos
  rw [hdim] at hle
  omega

/-- Reverse Cauchy--Schwarz from the genuine positive inertia index.
The second vector may have negative, zero, or positive square. -/
theorem reverse_cauchy_schwarz_of_sigPos_le_one [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (hindex : sigPos B.toQuadraticMap ≤ 1)
    (x y : V) (hx : 0<B x x) :
    B x x*B y y ≤ (B x y)^2 := by
  let t : ℝ := B x y/B x x
  have horth : B x (y-t • x)=0 := by
    simp only [map_sub,map_smul,smul_eq_mul]
    dsimp [t]
    field_simp
    ring
  have hnon := orthogonal_nonpos_of_sigPos_le_one B hB hindex x (y-t • x) hx horth
  have hexp : B (y-t • x) (y-t • x)= B y y-2*t*B x y+t^2*B x x := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hB.eq y x]
    ring
  rw [hexp] at hnon
  have hm := mul_nonpos_of_nonpos_of_nonneg hnon hx.le
  dsimp [t] at hm
  field_simp at hm
  nlinarith

/-- The degenerate boundary is included: zero square gives a zero left side. -/
theorem reverse_cauchy_schwarz_of_nonneg [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (hindex : sigPos B.toQuadraticMap ≤ 1)
    (x y : V) (hx : 0≤B x x) :
    B x x*B y y ≤ (B x y)^2 := by
  rcases eq_or_lt_of_le hx with hz | hp
  · rw [←hz,zero_mul]
    exact sq_nonneg _
  · exact reverse_cauchy_schwarz_of_sigPos_le_one B hB hindex x y hp

/-- A common positive covering degree preserves precisely the same inequality.
This algebraic fact does not assert a geometric projection formula. -/
lemma common_positive_scale_iff (a b c δ : ℝ) (hδ : 0<δ) :
    (δ*a)*(δ*c) ≤ (δ*b)^2 ↔ a*c ≤ b^2 := by
  have hp : 0<δ^2 := sq_pos_of_pos hδ
  rw [show (δ*a)*(δ*c)=δ^2*(a*c) by ring,mul_pow]
  exact mul_le_mul_iff_right₀ hp

end WP.NefFoundations
