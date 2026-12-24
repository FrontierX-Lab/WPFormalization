import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingObstruction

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

variable [IsLocalRing A] [Algebra A D] [Module.Flat A D] [Algebra A P]

local notation "m" => IsLocalRing.maximalIdeal A
local notation "a₀" => algebraMap A D

/-- Near a node satisfying u·v = e, the relations of any polynomial
presentation obstruct a first-order lift of the chosen point. -/
theorem incompatible (e : A) (he : e ≠ 0) (hk : ∀ a ∈ m, a * e = 0)
    (σ : K →+* A) (ρ : A →+* K) (hρ : ρ.comp σ = RingHom.id K)
    (hm : RingHom.ker ρ = m)
    (p : P →+* B) (hp : Function.Surjective p)
    (j : B →+* E) (hj : j.Etale) (r : D →+* E) (hr : Function.Surjective r)
    (v : E →+* K) (hv : ∀ a, v (r (a₀ a)) = ρ a)
    (ha : ∀ a ∈ m, r (a₀ a) = 0)
    (hker : ∀ d, r d = 0 ↔ a₀ e ∣ d)
    {x y : D} (hx : v (r x) = 0) (hy : v (r y) = 0) (hxy : x * y = a₀ e)
    (l : P →ₐ[A] D) (hl : ∀ a, r (l a) = j (p a))
    (β : P →ₐ[A] A) (hb : ∀ a, ρ (β a) = v (j (p a)))
    (hc : ∀ a, p a = 0 → ∃ d, l a - a₀ (β a) = a₀ e * d ∧ v (r d) = 0) :
    False := by
  let I := Ideal.span {a₀ e} * RingHom.ker (v.comp r)
  let q := Ideal.Quotient.mk I
  have hI (z : D) : q z = 0 ↔ ∃ d, v (r d) = 0 ∧ a₀ e * d = z :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton_mul
  have hz := (hker (a₀ e)).mpr dvd_rfl
  let f := Ideal.Quotient.lift I r (fun z h => (hker _).mpr (by
    obtain ⟨d,_,hd⟩ := Ideal.mem_span_singleton_mul.mp h
    exact ⟨d,hd.symm⟩))
  have hf : Function.Surjective f := fun t => by
    obtain ⟨z,rfl⟩ := hr t
    exact ⟨q z,rfl⟩
  have annihilate (u w : D ⧸ I) (hu : f u = 0) (hw : v (f w) = 0) : u * w = 0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨c,hc⟩ := (hker a).mp hu
    rw [← map_mul]
    exact (hI _).mpr ⟨c * b,by rw [map_mul,map_mul,show v (r b) = 0 from hw,mul_zero],
      by rw [hc,mul_assoc]⟩
  have hne : q x * q y ≠ 0 := by
    rw [← map_mul,hxy]
    intro h
    obtain ⟨d,hd,hd'⟩ := (hI _).mp h
    have hh : Ideal.map (a₀) (m) ≤ RingHom.ker r :=
      Ideal.map_le_iff_le_comap.mpr (fun a h => ha a h)
    have hd'' : r (d - 1) = 0 := hh
      ((SocleCover.socle_equation (a₀) (RingHom.flat_algebraMap_iff.mpr inferInstance)
        e he hk _).mpr (by rw [mul_sub,hd',mul_one,sub_self]))
    have hh' := congrArg v hd''
    rw [map_sub,map_one,map_sub,map_one,hd,zero_sub,map_zero] at hh'
    exact neg_ne_zero.mpr one_ne_zero hh'
  let t := ((a₀).comp β.toRingHom)
  let u := (a₀).comp (σ.comp (ρ.comp β.toRingHom))
  refine obstruction_on_relations p hp j hj f hf v annihilate (x := q x) (y := q y)
    hx hy (by rw [← map_mul,hxy]; exact hz) hne
    (q.comp l.toRingHom) (q.comp t) (q.comp u) hl ?_ ?_ ?_
  · intro a
    change r (a₀ (β a)) = r (a₀ (σ (ρ (β a))))
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    apply ha
    rw [← hm,RingHom.mem_ker,map_sub,show ρ (σ _) = _ from DFunLike.congr_fun hρ _]
    exact sub_self _
  · intro a
    change v (r (l a)) = v (r (a₀ (β a)))
    rw [hl,hv,hb]
  intro a h
  obtain ⟨d,hd,hd'⟩ := hc a h
  change q (l a) - q (a₀ (β a)) + q (a₀ (σ (ρ (β a)))) = 0
  rw [hb,h,map_zero,map_zero,map_zero,map_zero,map_zero,add_zero,← map_sub]
  exact (hI _).mpr ⟨d,hd',hd.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
