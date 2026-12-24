import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSmoothLimit
/-! The equality case determines the conductor square over two separate branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K]

open PencilTangent

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra K R]
    [Algebra R B] [Algebra R C] [Algebra K B] [IsScalarTower K R B]
    [Algebra K C] [IsScalarTower K R C] (ρ : R →ₐ[K] K) (i : B →ₐ[R] C)
variable [IsDomain R] [Free R B] [Module.Finite R B] [Free R C] [Module.Finite R C]
    (hi : Injective i) {d : R} (hd : d ≠ 0) (hs : ∀ c, d • c ∈ i.toLinearMap.range)
    [IsAlgClosed K] {σ : Type} [Fintype σ] (v : σ → B →ₐ[K] K)
    (hv : ∀ u : B →ₐ[K] K, (∀ r, u (algebraMap R B r) = ρ r) → ∃ z, v z = u)
    {t : R} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r) (ht : t ≠ 0)

include ht in
theorem trace_inj {q : B} (hq : q ^ 2 = (algebraMap R B t) ^ 2)
    (h : ∀ f : Dual R B, ∃ x, ∀ y, Algebra.trace R B (x * y) = f (q * y)) :
    Injective (Algebra.traceForm R B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have he (f : Dual R B) : f (q * z) = 0 := by
    obtain ⟨x,hx⟩ := h f
    rw [← hx, mul_comm]
    exact DFunLike.congr_fun hz x
  have hz' : q * z = 0 := by
    let b := Free.chooseBasis R B
    apply b.equivFun.injective
    rw [map_zero]
    exact funext fun j => he (b.coord j)
  apply smul_right_injective B (pow_ne_zero 2 ht)
  change t ^ 2 • z = t ^ 2 • (0 : B)
  rw [smul_zero, Algebra.smul_def, map_pow, ← hq, sq, mul_assoc, hz', mul_zero]

include hi hd hs hv hk ht

omit [Fintype σ] in
theorem smooth_criterion [Finite σ] [CharZero K] (hu : Injective v)
    (he : ∀ z r, v z (algebraMap R B r) = ρ r)
    (h : ∀ f : Dual R B, ∃ x, ∀ y, Algebra.trace R B (x * y) = t * f y) :
    Surjective i := by
  let _ := Fintype.ofFinite σ
  obtain ⟨_,hl⟩ := smooth_bound ρ hk v hu he h
  have hn := trace_inj (B := B) ht rfl (by
    intro f
    obtain ⟨x,hx⟩ := h f
    exact ⟨x,fun y => by rw [hx, ← Algebra.smul_def, map_smul, smul_eq_mul]⟩)
  exact smooth_of_bound ρ i hi hd hs hn v hv hl

theorem node_criterion {q : B} (hq : q ^ 2 = (algebraMap R B t) ^ 2)
    (h : ∀ f : Dual R B, ∃ x, ∀ y, Algebra.trace R B (x * y) = f (q * y))
    (w : (σ × Bool) → C →ₐ[K] K) (hw : Injective w)
    (he : ∀ p b, w p (i b) = v p.1 b) :
    finrank K (C ⧸ i.toLinearMap.range) = Fintype.card σ ∧
    ∀ c : C, (∃ b, i b = c) ↔ ∀ z, w (z, true) c = w (z, false) c := by
  obtain ⟨_,hl⟩ := node_bound ρ hk ht hq h
  exact pinch_of_bound ρ i hi hd hs (trace_inj ht hq h) v hv hl w hw he

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
