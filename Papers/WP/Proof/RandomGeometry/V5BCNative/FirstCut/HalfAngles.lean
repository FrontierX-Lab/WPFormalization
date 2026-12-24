import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.SpinePath

/-! The actual lambda-quadratic halves are the literal Euclidean half-angle
tests on positive stored angle pairs. No geometry compatibility assumption. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstCut
open Common WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot

lemma normalized_nonobtuse (c : Code) (v : Vertex c) (ab : ℝ × ℝ)
    (hv : vertexAngles c v = some ab) (j : Fin 3) :
    NonobtuseHalf c v j ↔
      0 ≤ headLambdas ab (j+1)^2 + headLambdas ab (j+2)^2 - headLambdas ab j^2 := by
  simp only [NonobtuseHalf,hv]
  simp_rw [actual_vertexLambdas_head c v ab hv]
  have hp : 0 < (incomingLambda c v)^2 := sq_pos_of_pos (Real.exp_pos _)
  have he : (incomingLambda c v * headLambdas ab (j+1))^2 +
      (incomingLambda c v * headLambdas ab (j+2))^2 -
      (incomingLambda c v * headLambdas ab j)^2 =
      (incomingLambda c v)^2 *
        (headLambdas ab (j+1)^2 + headLambdas ab (j+2)^2 - headLambdas ab j^2) := by ring
  rw [he]
  exact mul_nonneg_iff_of_pos_left hp

lemma raw_incoming_nonobtuse (a b : ℝ) (ha : 0<a) (hb : 0<b) (hS : a+b<Real.pi) :
    (0 ≤ (Real.sin a/Real.sin (a+b))^2 + (Real.sin b/Real.sin (a+b))^2 - 1) ↔
      Real.pi/2 ≤ a+b := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hss : 0 < Real.sin (a+b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hS
  have hq : (Real.sin a/Real.sin (a+b))^2 + (Real.sin b/Real.sin (a+b))^2 - 1 =
      (-2*Real.sin a*Real.sin b*Real.cos (a+b))/Real.sin (a+b)^2 := by
    field_simp
    nlinarith [sin_sum_cosine_law a b]
  rw [hq,le_div_iff₀ (sq_pos_of_pos hss),zero_mul]
  have hp : 0 < 2*Real.sin a*Real.sin b := by positivity
  have hc : (0 ≤ -2*Real.sin a*Real.sin b*Real.cos (a+b)) ↔ Real.cos (a+b)≤0 := by
    constructor <;> intro h <;> nlinarith
  rw [hc,←Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨by linarith,le_of_lt hS⟩
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

lemma sin_outgoing_cosine_law (a b : ℝ) :
    Real.sin (a+b)^2 + Real.sin b^2 - Real.sin a^2 =
      2*Real.sin (a+b)*Real.sin b*Real.cos a := by
  have h := sin_sum_cosine_law b (Real.pi-(a+b))
  rw [show b+(Real.pi-(a+b))=Real.pi-a by ring,
    Real.sin_pi_sub,Real.sin_pi_sub,Real.cos_pi_sub] at h
  nlinarith

lemma raw_left_nonobtuse (a b : ℝ) (ha : 0<a) (hb : 0<b) (hS : a+b<Real.pi) :
    (0 ≤ (Real.sin b/Real.sin (a+b))^2 + 1 - (Real.sin a/Real.sin (a+b))^2) ↔
      a ≤ Real.pi/2 := by
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hss : 0 < Real.sin (a+b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hS
  have hq : (Real.sin b/Real.sin (a+b))^2 + 1 - (Real.sin a/Real.sin (a+b))^2 =
      (2*Real.sin (a+b)*Real.sin b*Real.cos a)/Real.sin (a+b)^2 := by
    field_simp
    nlinarith [sin_outgoing_cosine_law a b]
  rw [hq,le_div_iff₀ (sq_pos_of_pos hss),zero_mul]
  have hp : 0 < 2*Real.sin (a+b)*Real.sin b := by positivity
  have hc : (0 ≤ 2*Real.sin (a+b)*Real.sin b*Real.cos a) ↔ 0≤Real.cos a := by
    constructor <;> intro h <;> nlinarith
  rw [hc,←Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.le_iff_ge
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ ⟨ha.le,by linarith⟩

theorem nonobtuse_incoming_iff (c : Code) (v : Vertex c) (ab : ℝ × ℝ)
    (hv : vertexAngles c v = some ab)
    (ha : 0<ab.1) (hb : 0<ab.2) (hS : ab.1+ab.2<Real.pi) :
    NonobtuseHalf c v 0 ↔ Real.pi/2 ≤ ab.1+ab.2 := by
  rw [normalized_nonobtuse c v ab hv]
  simpa [headLambdas] using raw_incoming_nonobtuse ab.1 ab.2 ha hb hS

theorem nonobtuse_left_iff (c : Code) (v : Vertex c) (ab : ℝ × ℝ)
    (hv : vertexAngles c v = some ab)
    (ha : 0<ab.1) (hb : 0<ab.2) (hS : ab.1+ab.2<Real.pi) :
    NonobtuseHalf c v 1 ↔ ab.1 ≤ Real.pi/2 := by
  rw [normalized_nonobtuse c v ab hv]
  simpa [headLambdas] using raw_left_nonobtuse ab.1 ab.2 ha hb hS

theorem nonobtuse_right_iff (c : Code) (v : Vertex c) (ab : ℝ × ℝ)
    (hv : vertexAngles c v = some ab)
    (ha : 0<ab.1) (hb : 0<ab.2) (hS : ab.1+ab.2<Real.pi) :
    NonobtuseHalf c v 2 ↔ ab.2 ≤ Real.pi/2 := by
  rw [normalized_nonobtuse c v ab hv]
  simpa [headLambdas,add_comm] using raw_left_nonobtuse ab.2 ab.1 hb ha (by linarith)

end WP.V5.Brownian.BC.FirstCut
