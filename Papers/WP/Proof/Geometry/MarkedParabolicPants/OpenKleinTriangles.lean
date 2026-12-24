import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-! Strict barycentric inequalities are open and furnish literal finite
convex-hull neighborhoods in the Klein plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function Topology Metric

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

abbrev KleinTriangle := ℂ × ℂ × ℂ

private def areaDet (p q : ℂ) : ℝ := p.re*q.im-p.im*q.re

/-- Positive oriented determinant and all three strictly positive unnormalized
barycentric coordinates. -/
def insideKleinTriangle (z : ℂ) (t : KleinTriangle) : Prop :=
  0 < areaDet (t.2.1-t.1) (t.2.2-t.1) ∧
  0 < areaDet (t.2.1-z) (t.2.2-z) ∧
  0 < areaDet (t.2.2-z) (t.1-z) ∧
  0 < areaDet (t.1-z) (t.2.1-z)

theorem insideKleinTriangle_open : IsOpen {q : ℂ × KleinTriangle | insideKleinTriangle q.1 q.2} := by
  have h (f g : ℂ × KleinTriangle → ℂ) (hf : Continuous f) (hg : Continuous g) :
      IsOpen {q | 0 < areaDet (f q) (g q)} := by
    apply isOpen_lt continuous_const
    exact (((Complex.continuous_re.comp hf).mul (Complex.continuous_im.comp hg)).sub
      ((Complex.continuous_im.comp hf).mul (Complex.continuous_re.comp hg)))
  exact (h _ _ (by fun_prop) (by fun_prop)).inter
    ((h _ _ (by fun_prop) (by fun_prop)).inter
      ((h _ _ (by fun_prop) (by fun_prop)).inter (h _ _ (by fun_prop) (by fun_prop))))

private theorem insideKleinTriangle_mem_convexHull {z : ℂ} {t : KleinTriangle}
    (h : insideKleinTriangle z t) : z ∈ convexHull ℝ {t.1,t.2.1,t.2.2} := by
  rcases t with ⟨p,q,r⟩
  let D := areaDet (q-p) (r-p)
  let A := areaDet (q-z) (r-z)
  let B := areaDet (r-z) (p-z)
  let C := areaDet (p-z) (q-z)
  obtain ⟨hD,hA,hB,hC⟩ := h
  change 0 < D at hD
  change 0 < A at hA
  change 0 < B at hB
  change 0 < C at hC
  have hSum : A+B+C = D := by
    simp only [A,B,C,D,areaDet,Complex.sub_re,Complex.sub_im]
    ring
  have hLin : A • p + B • q + C • r = D • z := by
    apply Complex.ext <;>
      simp only [A,B,C,D,areaDet,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.sub_re,Complex.sub_im,smul_eq_mul] <;> ring
  let w : Fin 3 → ℝ := ![A,B,C]
  let v : Fin 3 → ℂ := ![p,q,r]
  have hSum' : ∑ i : Fin 3, w i = D := by
    rw [Fin.sum_univ_three]
    exact hSum
  have hPos (i : Fin 3) : 0 ≤ w i := by
    fin_cases i
    · exact hA.le
    · exact hB.le
    · exact hC.le
  have hVerts (i : Fin 3) : v i ∈ ({p,q,r} : Set ℂ) := by
    fin_cases i <;> simp [v]
  have hMem := Finset.centerMass_mem_convexHull Finset.univ (fun i _ => hPos i)
    (hSum'.symm ▸ hD) (fun i _ => hVerts i)
  have he : (Finset.univ : Finset (Fin 3)).centerMass w v = z := by
    unfold Finset.centerMass
    rw [hSum',Fin.sum_univ_three]
    change D⁻¹ • (A • p+B • q+C • r) = z
    rw [hLin,smul_smul,inv_mul_cancel₀ hD.ne',one_smul]
  rwa [he] at hMem

theorem insideKleinTriangle_mem_interior {z : ℂ} {t : KleinTriangle}
    (h : insideKleinTriangle z t) :
    z ∈ interior (convexHull ℝ {t.1,t.2.1,t.2.2}) := by
  let U := (fun z : ℂ => (z,t)) ⁻¹' {q | insideKleinTriangle q.1 q.2}
  have hU : IsOpen U := insideKleinTriangle_open.preimage (continuous_id.prodMk continuous_const)
  exact interior_maximal (fun _ hz => insideKleinTriangle_mem_convexHull hz) hU h

private theorem small_triangle (x : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : KleinTriangle, t.1 ∈ ball x ε ∧ t.2.1 ∈ ball x ε ∧ t.2.2 ∈ ball x ε ∧
      insideKleinTriangle x t := by
  let a : ℝ := ε/4
  have ha : 0 < a := by dsimp [a]; positivity
  let v₁ : ℂ := ⟨2*a,0⟩
  let v₂ : ℂ := ⟨-a,a⟩
  let v₃ : ℂ := ⟨-a,-a⟩
  have hv₁ : ‖v₁‖ < ε := by
    have h := Complex.norm_le_abs_re_add_abs_im v₁
    change ‖v₁‖ ≤ |2*a|+|(0 : ℝ)| at h
    rw [abs_of_pos (by positivity),abs_zero,add_zero] at h
    exact h.trans_lt (by dsimp [a]; linarith)
  have hv₂ : ‖v₂‖ < ε := by
    have h := Complex.norm_le_abs_re_add_abs_im v₂
    change ‖v₂‖ ≤ |-a|+|a| at h
    rw [abs_neg,abs_of_pos ha] at h
    exact h.trans_lt (by dsimp [a]; linarith)
  have hv₃ : ‖v₃‖ < ε := by
    have h := Complex.norm_le_abs_re_add_abs_im v₃
    change ‖v₃‖ ≤ |-a|+|-a| at h
    rw [abs_neg,abs_of_pos ha] at h
    exact h.trans_lt (by dsimp [a]; linarith)
  refine ⟨(x+v₁,x+v₂,x+v₃),?_,?_,?_,?_⟩
  · change dist (x+v₁) x < ε
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hv₁
  · change dist (x+v₂) x < ε
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hv₂
  · change dist (x+v₃) x < ε
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hv₃
  · simp only [insideKleinTriangle,add_sub_add_left_eq_sub,add_sub_cancel_left]
    have h₁ : areaDet (v₂-v₁) (v₃-v₁) = 6*a^2 := by
      simp only [v₁,v₂,v₃,areaDet,Complex.sub_re,Complex.sub_im]
      ring
    have h₂ : areaDet v₂ v₃ = 2*a^2 := by dsimp [v₂,v₃,areaDet]; ring
    have h₃ : areaDet v₃ v₁ = 2*a^2 := by dsimp [v₁,v₃,areaDet]; ring
    have h₄ : areaDet v₁ v₂ = 2*a^2 := by dsimp [v₁,v₂,areaDet]; ring
    rw [h₁,h₂,h₃,h₄]
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩

/-- Even if an initial convex hull has not been shown closed,
a point in the interior of its closure has a strict triangle with actual
vertices from that hull. -/
theorem insideKleinTriangle_of_interior_closure {A : Set ℂ} {z : ℂ}
    (hz : z ∈ interior (closure A)) :
    ∃ t : KleinTriangle, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ insideKleinTriangle z t := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨v,hv₁,hv₂,hv₃,hv⟩ := small_triangle z ε hε
  let U := (fun t : KleinTriangle => (z,t)) ⁻¹' {p | insideKleinTriangle p.1 p.2}
  have hU : IsOpen U := insideKleinTriangle_open.preimage (continuous_const.prodMk continuous_id)
  have hNear : U ∈ 𝓝 v := hU.mem_nhds hv
  have hCl : v ∈ closure (A ×ˢ A ×ˢ A) := by
    rw [closure_prod_eq,closure_prod_eq]
    exact ⟨hBall hv₁,hBall hv₂,hBall hv₃⟩
  obtain ⟨t,ht,hInt⟩ := mem_closure_iff_nhds.mp hCl U hNear
  exact ⟨t,hInt.1,hInt.2.1,hInt.2.2,ht⟩

#print axioms insideKleinTriangle_mem_interior
#print axioms insideKleinTriangle_of_interior_closure

end WP.V5.Stage1.MarkedPantsFamilyProposal
