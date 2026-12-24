import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEtaleRoot

/-! The local branch of a standard étale morphism is continuous on its entire domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

variable {R S : Type} [CommRing R] [CommRing S]

def SectionAt {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : Y → X) (w : Y) :=
  ∃ v : X → Y, v (p w) = w ∧
    (∀ᶠ x in 𝓝 (p w), p (v x) = x ∧ ContinuousAt v x) ∧
    ∀ᶠ y in 𝓝 w, v (p y) = y

theorem precomp (f : R →+* S) : Continuous (fun t : S →+* ℂ => t.comp f) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_eval.mpr fun r => (continuous_eval (f r)).continuousAt

theorem continuous_eval₂ (P : R[X]) :
    Continuous (fun q : (R →+* ℂ) × ℂ => P.eval₂ q.1 q.2) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial n r =>
    simp only [eval₂_monomial]
    exact ((continuous_eval r).comp continuous_fst).mul (continuous_snd.pow n)

variable {w : S →+* ℂ} [Algebra R S] (P : StandardEtalePresentation R S)

theorem branch_ext {u v : S →+* ℂ} {r : R →+* ℂ}
    (hu : u.comp (algebraMap R S) = r) (hv : v.comp (algebraMap R S) = r)
    (h : u P.x = v P.x) : u = v := by
  let := r.toAlgebra
  let U : S →ₐ[R] ℂ := ⟨u, RingHom.congr_fun hu⟩
  let V : S →ₐ[R] ℂ := ⟨v, RingHom.congr_fun hv⟩
  exact congrArg AlgHom.toRingHom (P.hom_ext (f₁ := U) (f₂ := V) h)

theorem branch_spec {r : R →+* ℂ} (hw : w.comp (algebraMap R S) = r) :
    P.f.eval₂ r (w P.x) = 0 ∧ P.g.eval₂ r (w P.x) ≠ 0 ∧
      P.f.derivative.eval₂ r (w P.x) ≠ 0 := by
  let := r.toAlgebra
  let W : S →ₐ[R] ℂ := ⟨w, RingHom.congr_fun hw⟩
  have h := P.hasMap.map W
  exact ⟨h.1, h.2.ne_zero, (h.isUnit_derivative_f P.P).ne_zero⟩

theorem branch_exists {r : R →+* ℂ} {u : ℂ} (hf : P.f.eval₂ r u = 0)
    (hg : P.g.eval₂ r u ≠ 0) :
    ∃ b : S →+* ℂ, b.comp (algebraMap R S) = r ∧ b P.x = u := by
  let := r.toAlgebra
  have H : P.HasMap u := ⟨hf, isUnit_iff_ne_zero.mpr hg⟩
  let B := (P.lift u H).comp P.equivRing.toAlgHom
  refine ⟨B.toRingHom, RingHom.ext fun z => B.commutes z, ?_⟩
  change P.lift u H (P.equivRing P.x) = u
  rw [P.equivRing_x, P.P.lift_X]

theorem branch_value (s : S) :
    ∃ p : R[X], ∃ n : ℕ, ∀ {r : R →+* ℂ} {b : S →+* ℂ},
      b.comp (algebraMap R S) = r →
      p.eval₂ r (b P.x) / (P.g.eval₂ r (b P.x)) ^ n = b s := by
  obtain ⟨p, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  refine ⟨p, n, ?_⟩
  intro r b hb
  let := r.toAlgebra
  let B : S →ₐ[R] ℂ := ⟨b, RingHom.congr_fun hb⟩
  have h' := congrArg B h
  rw [map_mul, map_pow, ← aeval_algHom_apply, ← aeval_algHom_apply] at h'
  exact (div_eq_iff (pow_ne_zero n (branch_spec P hb).2.1)).mpr h'.symm




include P in
theorem standard_section (w : S →+* ℂ) :
    SectionAt (fun t : S →+* ℂ => t.comp (algebraMap R S)) w := by
  classical
  let ρ := algebraMap R S
  let a := w.comp ρ
  obtain ⟨hf, hg, hd⟩ := branch_spec P (show w.comp ρ = a from rfl)
  obtain ⟨u,hu,hs,huniq⟩ := root P.f hf hd
  have hg' : P.g.eval₂ a (u a) ≠ 0 := by rw [hu]; exact hg
  have hv := ((continuous_eval₂ P.g).continuousAt.comp
    (continuousAt_id.prodMk_nhds hs.self_of_nhds.1)).eventually_ne hg'
  let Q (z : R →+* ℂ) (v : S →+* ℂ) := v.comp ρ = z ∧ v P.x = u z
  let b : (R →+* ℂ) → S →+* ℂ := fun z => if h : ∃ v, Q z v then h.choose else w
  have hb : ∀ᶠ z in 𝓝 a, Q z (b z) := by
    filter_upwards [hs,hv] with z h₁ h₂
    have hex : ∃ v, Q z v := branch_exists P h₁.2 h₂
    simpa only [b,dite_eq_left hex] using hex.choose_spec
  refine ⟨b,branch_ext P hb.self_of_nhds.1 rfl (hb.self_of_nhds.2.trans hu),?_,?_⟩
  · filter_upwards [hs,hb.eventually_nhds,hv] with z hz h h'
    refine ⟨h.self_of_nhds.1,tendsto_eval.mpr fun s => ?_⟩
    obtain ⟨p,n,hn⟩ := branch_value P s
    have ht : ContinuousAt (fun y => (y,u y)) z := continuousAt_id.prodMk_nhds hz.1
    have hc := ((continuous_eval₂ p).continuousAt.comp ht).div
      (((continuous_eval₂ P.g).continuousAt.comp ht).pow n) (pow_ne_zero n h')
    apply ContinuousAt.congr hc
    filter_upwards [h] with y hy
    simpa only [Function.comp_apply,hy.2,Pi.div_apply,Pi.pow_apply] using hn hy.1
  · have ht := ((precomp ρ).prodMk (continuous_eval P.x)).tendsto w
    filter_upwards [ht.eventually huniq,((precomp ρ).tendsto w).eventually hb] with y he hy
    exact branch_ext P hy.1 rfl (hy.2.trans (he.mp (branch_spec P rfl).1))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
