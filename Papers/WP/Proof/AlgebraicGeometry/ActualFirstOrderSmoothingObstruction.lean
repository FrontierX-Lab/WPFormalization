import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedUnobstructed

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

variable {A B E D P K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [CommRing P] [Field K]

theorem split (j : B →+* E) (hj : j.Etale)
    (u : B →+* D) (r : D →+* E) (he : ∀ b, r (u b) = j b)
    (hr : Function.Surjective r) (hn : RingHom.ker r ^ 2 = ⊥) :
    ∃ s : E →+* D, ∀ a, r (s a) = a := by
  let _ := j.toAlgebra
  let _ := u.toAlgebra
  let : Algebra.Etale B E := RingHom.etale_algebraMap.mp hj
  let q : D →ₐ[B] E := { toRingHom := r, commutes' := he }
  let I := RingHom.ker r
  let e := Ideal.Quotient.mkₐ B I
  let a := AlgHom.liftOfSurjective q hr e
    (show RingHom.ker q.toRingHom ≤ RingHom.ker e.toRingHom from
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨s,hs⟩ := Algebra.FormallySmooth.exists_lift I ⟨2,hn⟩ a
  refine ⟨s.toRingHom,?_⟩
  intro t
  obtain ⟨d,rfl⟩ := hr t
  have h : Ideal.Quotient.mk I (s (r d)) = Ideal.Quotient.mk I d := by
    exact (DFunLike.congr_fun hs (q d)).trans (AlgHom.liftOfSurjective_apply _ _ _ _ _)
  rw [← sub_eq_zero, ← map_sub]
  exact (Ideal.Quotient.eq.mp h : s (r d) - d ∈ I)

theorem obstruct (j : B →+* E) (hj : j.Etale)
    (u : B →+* D) (r : D →+* E) (he : ∀ b, r (u b) = j b)
    (hr : Function.Surjective r) (v : E →+* K)
    (hm : ∀ a b, r a = 0 → v (r b) = 0 → a * b = 0)
    {x y : D} (hx : v (r x) = 0) (hy : v (r y) = 0)
    (hz : r (x * y) = 0) (hne : x * y ≠ 0) : False := by
  have hn : RingHom.ker r ^ 2 = ⊥ := by
    rw [pow_two]
    apply bot_unique
    exact Ideal.mul_le.mpr fun a ha b hb => hm a b ha ((congrArg v
      (RingHom.mem_ker.mp hb)).trans (map_zero _))
  obtain ⟨s, hs⟩ := split j hj u r he hr hn
  have h := hm (x - s (r x)) y (by rw [map_sub,hs,sub_self]) hy
  have h' := hm (y - s (r y)) (s (r x)) (by rw [map_sub,hs,sub_self]) (by rw [hs,hx])
  rw [sub_mul,sub_eq_zero] at h h'
  exact hne (by rw [h,mul_comm,h',← map_mul,← map_mul,mul_comm y,hz,map_zero])

theorem obstruction_on_relations (p : P →+* B) (hp : Function.Surjective p)
    (j : B →+* E) (hj : j.Etale) (r : D →+* E) (hr : Function.Surjective r)
    (v : E →+* K) (hm : ∀ a b, r a = 0 → v (r b) = 0 → a * b = 0)
    {x y : D} (hx : v (r x) = 0) (hy : v (r y) = 0)
    (hz : r (x * y) = 0) (hne : x * y ≠ 0)
    (l t u : P →+* D) (hl : ∀ a, r (l a) = j (p a))
    (ht : ∀ a, r (t a) = r (u a)) (hu : ∀ a, v (r (l a)) = v (r (t a)))
    (he : ∀ a, p a = 0 → l a - t a + u a = 0) : False := by
  have vanish (a b : P) : (t a - u a) * (l b - t b) = 0 :=
    hm _ _ (by rw [map_sub,ht,sub_self]) (by rw [map_sub,map_sub,hu,sub_self])
  let w : P →+* D := {
    toFun a := l a - t a + u a
    map_one' := by simp
    map_zero' := by simp
    map_add' a b := by simp only [map_add]; ring
    map_mul' a b := by
      simp only [map_mul]
      linear_combination vanish a b + vanish b a }
  let g := p.liftOfSurjective hp ⟨w, fun a ha => he a ha⟩
  apply obstruct j hj g r _ hr v hm hx hy hz hne
  intro b
  obtain ⟨a,rfl⟩ := hp b
  rw [show g (p a) = l a - t a + u a from RingHom.liftOfSurjective_comp_apply _ _ _ _,
    map_add, map_sub, ht, sub_add_cancel, hl]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
