import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAnalyticSimpleRoot

/-! A local analytic branch for standard étale morphisms. Uniqueness holds
even after a change of parameters and for merely convergent comparison maps. -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {R : Type*} [CommRing R] {a : E → R →+* ℂ} {x : E}
variable {S : Type*} [CommRing S] {w : S →+* ℂ}

def RegularNear (a : E → R →+* ℂ) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ r, AnalyticAt ℂ (fun z => a z r) y

structure LocalLift (ρ : R →+* S) (a : E → R →+* ℂ) (x : E)
    (w : S →+* ℂ) (b : E → S →+* ℂ) : Prop where
  at_center : b x = w
  over : ∀ᶠ z in 𝓝 x, (b z).comp ρ = a z
  analytic : RegularNear b x
  unique : ∀ {Y : Type} {l : Filter Y} {f : Y → E} {c : Y → S →+* ℂ},
    Tendsto f l (𝓝 x) → (∀ s, Tendsto (fun y => c y s) l (𝓝 (w s))) →
    (∀ᶠ y in l, (c y).comp ρ = a (f y)) → ∀ᶠ y in l, c y = b (f y)

variable [Algebra R S] (P : StandardEtalePresentation R S)

private theorem branch_ext {u v : S →+* ℂ} {r : R →+* ℂ}
    (hu : u.comp (algebraMap R S) = r) (hv : v.comp (algebraMap R S) = r)
    (h : u P.x = v P.x) : u = v := by
  let := r.toAlgebra
  let U : S →ₐ[R] ℂ := ⟨u, RingHom.congr_fun hu⟩
  let V : S →ₐ[R] ℂ := ⟨v, RingHom.congr_fun hv⟩
  exact congrArg AlgHom.toRingHom (P.hom_ext (f₁ := U) (f₂ := V) h)

private theorem branch_spec {r : R →+* ℂ} (hw : w.comp (algebraMap R S) = r) :
    P.f.eval₂ r (w P.x) = 0 ∧ P.g.eval₂ r (w P.x) ≠ 0 ∧
      P.f.derivative.eval₂ r (w P.x) ≠ 0 := by
  let := r.toAlgebra
  let W : S →ₐ[R] ℂ := ⟨w, RingHom.congr_fun hw⟩
  have h := P.hasMap.map W
  exact ⟨h.1, h.2.ne_zero, (h.isUnit_derivative_f P.P).ne_zero⟩

private theorem branch_exists {r : R →+* ℂ} {u : ℂ} (hf : P.f.eval₂ r u = 0)
    (hg : P.g.eval₂ r u ≠ 0) :
    ∃ b : S →+* ℂ, b.comp (algebraMap R S) = r ∧ b P.x = u := by
  let := r.toAlgebra
  have H : P.HasMap u := ⟨hf, isUnit_iff_ne_zero.mpr hg⟩
  let B := (P.lift u H).comp P.equivRing.toAlgHom
  refine ⟨B.toRingHom, RingHom.ext fun z => B.commutes z, ?_⟩
  change P.lift u H (P.equivRing P.x) = u
  rw [P.equivRing_x, P.P.lift_X]

private theorem branch_value (s : S) :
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
theorem standard_lift [CompleteSpace E] (ha : RegularNear a x)
    (hw : w.comp (algebraMap R S) = a x) :
    ∃ b : E → S →+* ℂ, LocalLift (algebraMap R S) a x w b := by
  classical
  obtain ⟨hf, hg, hd⟩ := branch_spec P hw
  obtain ⟨u, hu, he, hsol, huniq⟩ := simple_root ha.self_of_nhds P.f hf hd
  have hg' : P.g.eval₂ (a x) (u x) ≠ 0 := by rw [he]; exact hg
  have hv := (analytic_eval₂ ha.self_of_nhds hu P.g).continuousAt.eventually_ne hg'
  let Q (z : E) (v : S →+* ℂ) := v.comp (algebraMap R S) = a z ∧ v P.x = u z
  let b : E → S →+* ℂ := fun z => if h : ∃ v, Q z v then h.choose else w
  have hb : ∀ᶠ z in 𝓝 x, Q z (b z) := by
    filter_upwards [hsol, hv] with z h₁ h₂
    have hex : ∃ v, Q z v := branch_exists P h₁ h₂
    simpa only [b, dite_eq_left hex] using hex.choose_spec
  refine ⟨b, branch_ext P hb.self_of_nhds.1 hw (hb.self_of_nhds.2.trans he),
    hb.mono fun _ h => h.1, ?_, ?_⟩
  · unfold RegularNear at *
    filter_upwards [ha, hu.eventually_analyticAt, hv, eventually_eventually_nhds.mpr hb]
      with y hy huy hgy hby
    intro s
    obtain ⟨p, n, hn⟩ := branch_value P s
    apply ((analytic_eval₂ hy huy p).div ((analytic_eval₂ hy huy P.g).pow n)
      (pow_ne_zero n hgy)).congr
    filter_upwards [hby] with z hz
    simpa only [hz.2, Pi.div_apply, Pi.pow_apply] using hn hz.1
  · intro Y l f c hf' hc hcomp
    filter_upwards [hf'.eventually hb, (hf'.prodMk_nhds (hc P.x)).eventually huniq,
      hcomp] with y hy hu' hy'
    exact branch_ext P hy' hy.1 ((hu'.mp (branch_spec P hy').1).symm.trans hy.2.symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
